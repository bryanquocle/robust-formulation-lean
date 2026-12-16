"""CI audits for the Lean package (v0.9.0 Gate 3, WR-10 and WR-11).

Run from the repository root:

    python scripts/ci_audit.py scan       # banned constructs, comment- and string-aware
    python scripts/ci_audit.py axioms     # Lean environment audit + AxiomAudit set equality
    python scripts/ci_audit.py attacks    # replay every attack file against its manifest

Each subcommand exits 0 on success and 1 on failure. Nothing here edits a tracked file.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BANNED = ("sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler", "sorryAx")
_BANNED_RE = re.compile(r"(?<![A-Za-z0-9_'])(" + "|".join(BANNED) + r")(?![A-Za-z0-9_'!?])")
AUDIT_LEAN = ROOT / "scripts" / "axiom_audit.lean"
AXIOM_AUDIT = ROOT / "RobustFormulation" / "AxiomAudit.lean"
MANIFEST = ROOT / "scripts" / "attack_manifest.json"
AUDIT_COMMAND = "#robust_formulation_axiom_audit"


# ---------------------------------------------------------------------------------------------
# WR-11: Lean lexer (comments and strings) and banned-construct scan
# ---------------------------------------------------------------------------------------------

def strip_lean(text: str) -> str:
    """Blank out `--` line comments, nested `/- ... -/` block comments (doc comments included),
    string literals (with escapes) and raw strings `r#"..."#`, keeping every newline so line
    numbers survive. Character literals cannot hold an identifier and are left alone."""
    out = []
    i, n, depth = 0, len(text), 0

    def blank(s: str) -> str:
        return "".join("\n" if c == "\n" else " " for c in s)

    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append(blank(text[i]))
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(blank(text[i:j]))
            i = j
            continue
        m = re.match(r'r(#*)"', text[i:]) if text[i] == "r" and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")) else None
        if m:
            close = '"' + m.group(1)
            j = text.find(close, i + m.end())
            j = n if j < 0 else j + len(close)
            out.append(blank(text[i:j]))
            i = j
            continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(blank(text[i:j]))
            i = j
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def banned_hits(text: str) -> list:
    """(line, token) for every banned construct in code (not in comments or strings)."""
    code = strip_lean(text)
    hits = []
    for lineno, line in enumerate(code.split("\n"), 1):
        for m in _BANNED_RE.finditer(line):
            hits.append((lineno, m.group(1)))
    return hits


def lean_sources(root: Path = ROOT) -> list:
    files = [root / "RobustFormulation.lean"]
    files += sorted((root / "RobustFormulation").rglob("*.lean"))
    return [f for f in files if f.is_file()]


def scan(root: Path = ROOT) -> list:
    """(path, line, token) for every banned construct in the package sources."""
    found = []
    for f in lean_sources(root):
        for lineno, tok in banned_hits(f.read_text(encoding="utf8")):
            found.append((f.relative_to(root).as_posix(), lineno, tok))
    return found


# ---------------------------------------------------------------------------------------------
# WR-10: Lean environment audit and AxiomAudit.lean set equality
# ---------------------------------------------------------------------------------------------

def audit_targets(text: str) -> list:
    """Every `#print axioms <name>` target in code order (duplicates kept)."""
    return re.findall(r"^#print axioms\s+(\S+)", strip_lean(text), flags=re.M)


def compare_audit(explicit, targets) -> dict:
    """Exact set equality between the explicit public theorems and the audit targets."""
    exp, tgt = set(explicit), list(targets)
    counts = Counter(tgt)
    return {
        "missing": sorted(exp - set(tgt)),
        "stale": sorted(set(tgt) - exp),
        "duplicates": sorted(n for n, c in counts.items() if c > 1),
    }


def parse_env_audit(output: str) -> dict:
    lines = output.splitlines()
    get = {k: None for k in ("THEOREMS", "EXPLICIT_COUNT", "BAD")}
    for ln in lines:
        k, _, v = ln.partition(" ")
        if k in get and v.strip().isdigit():
            get[k] = int(v)
    return {
        "theorems": get["THEOREMS"],
        "explicit_count": get["EXPLICIT_COUNT"],
        "bad": [ln for ln in lines if ln.startswith(("AXIOM ", "NONSTANDARD "))],
        "explicit": [ln.split(" ", 1)[1] for ln in lines if ln.startswith("EXPLICIT ")],
    }


ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def nonstandard_reported(output: str) -> list:
    """Axioms outside the allowlist in `#print axioms` output (lists may wrap lines)."""
    found = set()
    for body in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output):
        found |= {a.strip() for a in body.split(",") if a.strip()} - ALLOWED_AXIOMS
    return sorted(found)


def lake() -> str:
    for cand in (Path.home() / ".elan" / "bin" / "lake", Path.home() / ".elan" / "bin" / "lake.exe"):
        if cand.exists():
            return str(cand)
    return "lake"


def run_lean(path: Path, timeout: int = 3600) -> tuple:
    p = subprocess.run([lake(), "env", "lean", str(path)], cwd=ROOT, capture_output=True,
                       text=True, encoding="utf8", errors="replace", timeout=timeout)
    return p.returncode, p.stdout + p.stderr


def env_audit_text(extra: str = "") -> str:
    """`scripts/axiom_audit.lean`, optionally with declarations inserted before the audit
    command (used by the tests to plant a nonstandard axiom)."""
    text = AUDIT_LEAN.read_text(encoding="utf8")
    if not extra:
        return text
    idx = text.rindex("\n" + AUDIT_COMMAND)
    return text[:idx] + "\n" + extra + "\n" + text[idx:]


def run_env_audit(extra: str = "") -> tuple:
    if not extra:
        code, out = run_lean(AUDIT_LEAN)
        return code, parse_env_audit(out), out
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "AxiomAuditProbe.lean"
        p.write_text(env_audit_text(extra), encoding="utf8")
        code, out = run_lean(p)
    return code, parse_env_audit(out), out


def axioms() -> int:
    code, env, out = run_env_audit()
    print(f"Compiled theorems under RobustFormulation.*: {env['theorems']}")
    print(f"Explicit public theorems: {env['explicit_count']}")
    if code != 0 or env["bad"] or env["theorems"] is None:
        print(out[-4000:])
        print("FAIL: Lean environment audit (custom axiom or nonstandard dependency)")
        return 1
    targets = audit_targets(AXIOM_AUDIT.read_text(encoding="utf8"))
    cmp = compare_audit(env["explicit"], targets)
    print(f"AxiomAudit.lean targets: {len(targets)} ({len(set(targets))} unique)")
    for k, v in cmp.items():
        print(f"{k}: {len(v)}")
        for name in v[:50]:
            print(f"  {name}")
    if any(cmp.values()):
        print("FAIL: AxiomAudit.lean does not list exactly the explicit public theorems")
        return 1
    acode, aout = run_lean(AXIOM_AUDIT)
    reports = len(re.findall(r"depends on axioms:|does not depend on any axioms", aout))
    print(f"AxiomAudit.lean reports: {reports}")
    if acode != 0 or reports != len(targets):
        print("FAIL: AxiomAudit.lean did not report once per target")
        return 1
    bad = nonstandard_reported(aout)
    if bad:
        print(f"FAIL: forbidden axioms in AxiomAudit output: {sorted(bad)}")
        return 1
    print("OK: 0 custom axioms, standard axioms only, AxiomAudit set equality holds")
    return 0


# ---------------------------------------------------------------------------------------------
# WR-11: attack manifest replay
# ---------------------------------------------------------------------------------------------

def error_lines(output: str, rel_path: str) -> list:
    """Sorted unique line numbers of `error` diagnostics reported for `rel_path`."""
    name = re.escape(Path(rel_path).name)
    pat = re.compile(r"^(?:[^\n]*[\\/])?" + name + r":(\d+):\d+: error", flags=re.M)
    return sorted({int(m) for m in pat.findall(output)})


def check_attack(entry: dict, code: int, output: str) -> list:
    """Problems with one attack replay against its manifest entry ([] when it matches)."""
    want_exit, want_lines = entry["exit"], entry["error_lines"]
    got = error_lines(output, entry["path"])
    problems = []
    if code != want_exit:
        problems.append(f"exit {code}, expected {want_exit}")
    if got != want_lines:
        problems.append(f"error lines {got}, expected {want_lines}")
    return problems


def load_manifest(path: Path = MANIFEST) -> list:
    data = json.loads(path.read_text(encoding="utf8"))
    entries = data["attacks"]
    for e in entries:
        if set(e) != {"path", "exit", "error_lines"}:
            raise ValueError(f"bad manifest entry: {e}")
        if (e["exit"] == 0) != (e["error_lines"] == []):
            raise ValueError(f"exit code and error lines disagree: {e}")
    return entries


def attacks() -> int:
    entries = load_manifest()
    on_disk = sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "audits").rglob("*Attack*.lean"))
    listed = sorted(e["path"] for e in entries)
    if on_disk != listed:
        print(f"FAIL: manifest lists {listed}, audits/ holds {on_disk}")
        return 1
    failed = 0
    for e in entries:
        code, out = run_lean(ROOT / e["path"])
        problems = check_attack(e, code, out)
        status = "OK" if not problems else "FAIL: " + "; ".join(problems)
        print(f"{e['path']}: exit {code}, lines {error_lines(out, e['path'])} -> {status}")
        failed += bool(problems)
    return 1 if failed else 0


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv == ["scan"]:
        found = scan()
        for path, lineno, tok in found:
            print(f"{path}:{lineno}: banned construct `{tok}`")
        print(f"Scanned {len(lean_sources())} Lean files: {len(found)} banned construct(s)")
        return 1 if found else 0
    if argv == ["axioms"]:
        return axioms()
    if argv == ["attacks"]:
        return attacks()
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
