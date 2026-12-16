"""Tests for scripts/ci_audit.py (v0.9.0 Gate 3, WR-10 and WR-11)."""
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import ci_audit as ca  # noqa: E402

HAVE_LAKE = Path(ca.lake()).exists() or shutil.which("lake") is not None


class WR11LexerScan(unittest.TestCase):
    def test_comments_and_strings_are_ignored(self):
        for src in ("-- sorry", 'def x := "sorry"', "/- admit -/", "/-- native_decide -/",
                    "/-! ofReduceBool -/", "/- outer /- sorry -/ still comment -/",
                    'def y := "a \\" sorry"', 'def z := r#"trustCompiler "quoted""#',
                    "theorem sorry_free : True := trivial", "def h' := 1 -- admit",
                    "def notsorry := 1", "def sorry' := 1"):
            with self.subTest(src=src):
                self.assertEqual(ca.banned_hits(src), [])

    def test_code_occurrences_are_found(self):
        cases = {
            "/- a -/ sorry": [(1, "sorry")],
            "theorem t : False := by\n  admit": [(2, "admit")],
            "example : 1 = 1 := by native_decide": [(1, "native_decide")],
            "/- /- nested -/ -/ sorry": [(1, "sorry")],
            "x := Lean.ofReduceBool a b c": [(1, "ofReduceBool")],
            "-- line\n/- block\n-/ trustCompiler": [(3, "trustCompiler")],
            '"str" sorry "str"': [(1, "sorry")],
        }
        for src, want in cases.items():
            with self.subTest(src=src):
                self.assertEqual(ca.banned_hits(src), want)

    def test_line_numbers_survive_stripping(self):
        src = '/- one\ntwo\n-/\n"three\nfour"\n-- five\nsorry'
        self.assertEqual(ca.strip_lean(src).count("\n"), src.count("\n"))
        self.assertEqual(ca.banned_hits(src), [(7, "sorry")])

    def test_recursive_scan_finds_subdirectory(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "RobustFormulation" / "Deep" / "Er").mkdir(parents=True)
            (root / "RobustFormulation.lean").write_text("import RobustFormulation.A\n")
            (root / "RobustFormulation" / "A.lean").write_text("-- sorry\ndef a := 1\n")
            (root / "RobustFormulation" / "Deep" / "Er" / "B.lean").write_text(
                "theorem b : True := by\n  sorry\n")
            self.assertEqual(ca.scan(root), [("RobustFormulation/Deep/Er/B.lean", 2, "sorry")])

    def test_package_is_clean(self):
        self.assertEqual(ca.scan(), [])
        self.assertGreater(len(ca.lean_sources()), 20)


class WR10AuditSetEquality(unittest.TestCase):
    def test_omission_plus_duplicate_at_constant_count_fails(self):
        explicit = ["A.t1", "A.t2", "A.t3"]
        good = ["A.t1", "A.t2", "A.t3"]
        bad = ["A.t1", "A.t2", "A.t2"]
        self.assertEqual(len(good), len(bad))
        self.assertFalse(any(ca.compare_audit(explicit, good).values()))
        cmp = ca.compare_audit(explicit, bad)
        self.assertEqual(cmp, {"missing": ["A.t3"], "stale": [], "duplicates": ["A.t2"]})

    def test_stale_entry_fails(self):
        cmp = ca.compare_audit(["A.t1"], ["A.t1", "A.gone"])
        self.assertEqual(cmp["stale"], ["A.gone"])

    def test_targets_ignore_commented_lines(self):
        text = "#print axioms A.t1\n-- #print axioms A.t2\n/- #print axioms A.t3 -/\n#print axioms A.t4\n"
        self.assertEqual(ca.audit_targets(text), ["A.t1", "A.t4"])

    def test_checked_in_audit_has_no_duplicates(self):
        targets = ca.audit_targets(ca.AXIOM_AUDIT.read_text(encoding="utf8"))
        self.assertEqual(len(targets), len(set(targets)))

    def test_nonstandard_reported_parses_wrapped_lists(self):
        out = ("'A.t' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
               "'A.u' depends on axioms: [propext, sorryAx]\n"
               "'A.v' does not depend on any axioms\n")
        self.assertEqual(ca.nonstandard_reported(out), ["sorryAx"])

    @unittest.skipUnless(HAVE_LAKE, "lake not installed")
    def test_live_environment_audit_matches_axiom_audit(self):
        code, env, out = ca.run_env_audit()
        self.assertEqual(code, 0, out[-2000:])
        self.assertEqual(env["bad"], [])
        self.assertEqual(env["explicit_count"], len(env["explicit"]))
        targets = ca.audit_targets(ca.AXIOM_AUDIT.read_text(encoding="utf8"))
        self.assertEqual(ca.compare_audit(env["explicit"], targets),
                         {"missing": [], "stale": [], "duplicates": []})

    @unittest.skipUnless(HAVE_LAKE, "lake not installed")
    def test_planted_axiom_and_sorry_fail_the_environment_audit(self):
        extra = ("namespace RobustFormulation.Probe\n"
                 "axiom planted : False\n"
                 "theorem usesPlanted : 1 = 2 := planted.elim\n"
                 "theorem usesSorry : 1 = 2 := by sorry\n"
                 "end RobustFormulation.Probe\n")
        code, env, out = ca.run_env_audit(extra)
        self.assertNotEqual(code, 0)
        self.assertIn("AXIOM RobustFormulation.Probe.planted", env["bad"])
        self.assertTrue(any(b.startswith("NONSTANDARD RobustFormulation.Probe.usesPlanted")
                            for b in env["bad"]), env["bad"])
        self.assertTrue(any(b.startswith("NONSTANDARD RobustFormulation.Probe.usesSorry")
                            and "sorryAx" in b for b in env["bad"]), env["bad"])


class WR11AttackManifest(unittest.TestCase):
    def test_manifest_covers_every_attack_file(self):
        entries = ca.load_manifest()
        on_disk = sorted(p.relative_to(ROOT).as_posix()
                         for p in (ROOT / "audits").rglob("*Attack*.lean"))
        self.assertEqual(sorted(e["path"] for e in entries), on_disk)
        self.assertEqual(len(entries), 9)

    def test_error_line_parsing_and_mismatch(self):
        e = {"path": "audits/x/XAttack.lean", "exit": 1, "error_lines": [13, 54]}
        out = ("audits/x/XAttack.lean:13:0: error: decide failed\n"
               "audits\\x\\XAttack.lean:54:0: error: decide failed\n"
               "audits/x/XAttack.lean:60:0: warning: unused\n"
               "audits/x/OtherAttack.lean:5:0: error: other file\n")
        self.assertEqual(ca.error_lines(out, e["path"]), [13, 54])
        self.assertEqual(ca.check_attack(e, 1, out), [])
        self.assertTrue(ca.check_attack(e, 0, out))
        self.assertTrue(ca.check_attack(e, 1, out.replace(":54:", ":55:")))
        self.assertTrue(ca.check_attack(dict(e, error_lines=[13]), 1, out))

    def test_manifest_rejects_inconsistent_entries(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "m.json"
            p.write_text('{"attacks": [{"path": "a", "exit": 0, "error_lines": [3]}]}')
            with self.assertRaises(ValueError):
                ca.load_manifest(p)


if __name__ == "__main__":
    unittest.main()
