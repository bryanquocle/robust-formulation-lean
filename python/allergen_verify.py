"""Phase 9 (SPEC.md §13, Option 9B): AllergenGraph pipeline, pure standard library.

* ``validate_allergen_csv`` / ``load_allergen_skus``: strict parsing of ``data/allergen_skus.csv``.
* An exact mirror of the Lean checker in ``RobustFormulation/AllergenGraph.lean`` (rework
  closure with fuel, line simulation, verdicts, antichain check, wash count, 9-bit checker,
  strict dedicated-line check, designated wrappers). Rework closures are memoized and
  de-duplicated in Python (Lean keeps lists with repeats; every check is set-based, so the
  verdicts agree).
* Input hardening: ``SKU`` / ``Run`` validate in ``__post_init__`` and again at every public
  boundary, so records built by bypassing ``__init__`` raise ``ValueError``; iterables are
  materialized once.
* ``non_major_ingredients`` pass an exact-token screen that rejects canonical major-allergen
  category and tree-nut species tokens (``shredded_coconut`` stays accepted, FDA Edition 5).
  Protein derivatives (sodium_caseinate, whey, ovalbumin, tahini), FDA Seafood List species
  names and 21 U.S.C. § 321(qq)(2)(A)-(B) highly refined oil / petition exemptions are NOT
  resolved by token matching; they are trusted inputs (master BOM and supplier COA), outside
  Phase 9's checked scope.

Legal and epistemic levels (kept separate): 21 U.S.C. § 343(w) direct and rework declaration;
21 U.S.C. § 343(a) truthful labels (free-from, "may contain"); 21 CFR § 117.135(c)(2)/(c)(3)
cross-contact, labeling and sanitation controls; 21 CFR § 101.4(a) ordinary ingredient names
(coconut); FDA Final Guidance Edition 5 (Jan 2025, non-binding: 12 tree nuts, coconut out,
voluntary PAL); and conservative internal plant policy (Line_B major-allergen-free as modeled
schedule dedication, not validated physical segregation; a dedicated line has no below-LOD
history; free-from has zero tolerance for below-LOD history; unresolved possible exposure, i.e.
supplier and equipment cross-contact not already a direct ingredient, carries "may contain").

Precautionary labeling is kept apart in three senses: voluntary FDA PAL (Edition 5, D.11-D.15;
truthful, never a substitute for § 343(w) declaration or preventive controls); the conservative
internal labeling policy above; and independent hazard assessment and 21 CFR § 117.135
preventive controls, which are not modeled. A "may contain" statement alone is never proof of
adequate physical risk control; actual allergen transfer, facility segregation, adulteration and
statutory misbranding determinations lie outside the model.
* A Dilworth solver (maximum antichain plus minimum chain cover by bipartite matching) that
  certifies the optimal wash counts used by the benchmarks.
* ``--emit-phase9 PATH``: writes ``RobustFormulation/Phase9Witnesses.lean`` after every benchmark
  verdict has been re-checked in Python (fail-closed before the output file is opened).

No SciPy, NumPy or ``solve_and_emit`` import: this module is independent of Phases 1-8.1.
"""
from __future__ import annotations

import argparse
import csv
import io
import itertools
import re
import sys
import unicodedata
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType

ROOT = Path(__file__).resolve().parent.parent
CANON_CSV = ROOT / "data" / "allergen_skus.csv"
WITNESS_PATH = ROOT / "RobustFormulation" / "Phase9Witnesses.lean"

CSV_HEADERS = ("sku_id", "sku_name", "direct_allergens", "supplier_cc",
               "non_major_ingredients", "free_from_claims", "notes")

# ---------------------------------------------------------------------------------------------
# Taxonomy (21 U.S.C. 343(w); FASTER Act 2021; FDA Final Guidance Edition 5, Jan 2025)
# ---------------------------------------------------------------------------------------------

CATEGORIES = ("milk", "egg", "fish", "crustacean_shellfish", "tree_nut", "peanut", "wheat",
              "soybean", "sesame")
TREE_NUTS = ("almond", "black_walnut", "brazil_nut", "california_walnut", "cashew", "hazelnut",
             "heartnut", "macadamia", "pecan", "pine_nut", "pistachio", "walnut")
FISH = ("salmon", "cod", "pollock", "tuna", "tilapia")
SHELLFISH = ("shrimp", "crab", "lobster", "crawfish")
SPECIES = MappingProxyType({"fish": FISH, "crustacean_shellfish": SHELLFISH,
                            "tree_nut": TREE_NUTS})
LEAN_CATEGORY = MappingProxyType({
    "milk": "milk", "egg": "egg", "fish": "fish", "crustacean_shellfish": "crustaceanShellfish",
    "tree_nut": "treeNut", "peanut": "peanut", "wheat": "wheat", "soybean": "soybean",
    "sesame": "sesame"})
# Not major allergens under FDA Edition 5 (declared by common or usual name, 21 CFR 101.4).
NON_MAJOR_EXCLUDED = ("coconut",)


def _camel(token: str) -> str:
    head, *rest = token.split("_")
    return head + "".join(p.capitalize() for p in rest)


def category_of(allergen: str) -> str:
    return allergen.split(":", 1)[0]


def category_members(cat: str) -> tuple:
    """Mirror of Lean ``categoryMembers``."""
    if cat in SPECIES:
        return tuple(f"{cat}:{s}" for s in SPECIES[cat])
    return (cat,)


def parse_allergen(token: str, *, allow_category: bool) -> tuple:
    """One CSV allergen token -> tuple of canonical specific sources.

    ``fish:cod`` / ``tree_nut:almond`` / ``milk`` are specific sources. A bare species-bearing
    category (``tree_nut``) is a category claim and is allowed only where ``allow_category``
    (free-from claims), where it expands to every recognized species."""
    if not isinstance(token, str) or token != token.strip() or not token:
        raise ValueError(f"bad allergen token {token!r}")
    if ":" in token:
        cat, sp = token.split(":", 1)
        if cat == "tree_nut" and sp in NON_MAJOR_EXCLUDED:
            raise ValueError("tree_nut:coconut is not a major food allergen under FDA Edition 5 "
                             "(Jan 2025); declare coconut by common name in non_major_ingredients")
        if cat not in SPECIES or sp not in SPECIES[cat]:
            raise ValueError(f"unknown allergen source {token!r}")
        return (token,)
    if token in NON_MAJOR_EXCLUDED:
        raise ValueError(f"{token!r} is not a major food allergen (FDA Edition 5)")
    if token not in CATEGORIES:
        raise ValueError(f"unknown allergen category {token!r}")
    if token in SPECIES:
        if not allow_category:
            raise ValueError(f"{token!r} needs a specific source (e.g. {token}:{SPECIES[token][0]})")
        return category_members(token)
    return (token,)


def lean_allergen(a: str) -> str:
    if ":" in a:
        cat, sp = a.split(":", 1)
        return f".{LEAN_CATEGORY[cat]} .{_camel(sp)}"
    return f".{LEAN_CATEGORY[a]}"


def lean_allergen_list(xs) -> str:
    return "[" + ", ".join(f"({lean_allergen(a)})" if " " in lean_allergen(a) else lean_allergen(a)
                           for a in xs) + "]"


# ---------------------------------------------------------------------------------------------
# Input hardening helpers
# ---------------------------------------------------------------------------------------------

def _ag_int(v, label="value") -> int:
    """Non-bool, non-negative ``int`` only."""
    if isinstance(v, bool) or not isinstance(v, int):
        raise ValueError(f"{label}: expected int, got {type(v).__name__}")
    if v < 0:
        raise ValueError(f"{label}: negative")
    return v


def _ag_seq(v, label="sequence") -> tuple:
    """Materialize a finite iterable once into a tuple; reject str, bytes, None, mappings and
    non-iterables (a string would silently iterate characters)."""
    if v is None or isinstance(v, (str, bytes, bytearray, dict, MappingProxyType)):
        raise ValueError(f"{label}: expected a sequence, got {type(v).__name__}")
    try:
        return tuple(v)
    except TypeError:
        raise ValueError(f"{label}: not iterable ({type(v).__name__})") from None


def _ag_allergens(v, label="allergens") -> tuple:
    xs = _ag_seq(v, label)
    for a in xs:
        if not isinstance(a, str):
            raise ValueError(f"{label}: allergen must be str")
        parse_allergen(a, allow_category=False)
    return xs


MAJOR_TOKENS = frozenset((
    "milk", "egg", "fish", "crustacean_shellfish", "crustacean", "shellfish", "tree_nut",
    "peanut", "wheat", "soybean", "soy", "soya", "sesame",
    "almond", "black_walnut", "brazil_nut", "california_walnut", "cashew", "filbert",
    "hazelnut", "filbert_hazelnut", "heartnut", "japanese_walnut", "heartnut_japanese_walnut",
    "macadamia", "pecan", "pine_nut", "pistachio", "walnut"))


def _non_major_token_hit(item: str):
    """First canonical major-allergen token in ``item`` (casefolded, split on ``_ - : `` and
    whitespace, every contiguous token run rejoined with ``_``), else None."""
    toks = [t for t in re.split(r"[_\-:\s]+", item.casefold()) if t]
    for i in range(len(toks)):
        for j in range(i + 1, len(toks) + 1):
            joined = "_".join(toks[i:j])
            if joined in MAJOR_TOKENS:
                return joined
    return None


def _ag_non_major(items) -> tuple:
    """Non-major ingredient names: materialized once, Unicode-hygienic, and free of canonical
    major-allergen category or tree-nut species tokens. Exact tokens only: derivatives such as
    ``sodium_caseinate`` or ``tahini``, Seafood List species and § 321(qq)(2) exemptions are not
    resolved here (trusted BOM / COA inputs)."""
    xs = _ag_seq(items, "non_major_ingredients")
    for x in xs:
        _text_ok(x, "non_major_ingredient")
        hit = _non_major_token_hit(x)
        if hit is not None:
            raise ValueError(f"non_major_ingredient {x!r} names major allergen token {hit!r}")
    return xs


def _validate_cleaning(c) -> tuple:
    """A cleaning action: ``("none",)``, ``("dry_brush",)``, ``("dedicated",)`` or
    ``("wet_wash", cleared_tuple, swab_below_lod_bool)``."""
    if not isinstance(c, tuple) or not c:
        raise ValueError("cleaning action must be a non-empty tuple")
    if c in (("none",), ("dry_brush",), ("dedicated",)):
        return c
    if len(c) == 3 and c[0] == "wet_wash":
        if not isinstance(c[1], tuple):
            raise ValueError("wet_wash cleared set must be a tuple")
        _ag_allergens(c[1], "cleared")
        if not isinstance(c[2], bool):
            raise ValueError("wet_wash swab_below_lod must be bool")
        return c
    raise ValueError(f"bad cleaning action {c!r}")


def trim_name(n: str) -> str:
    """Lean ``allergenTrimName``: ASCII space, tab, CR, LF only."""
    return n.strip(" \t\r\n")


def _text_ok(text: str, label: str) -> str:
    """Unicode hygiene for ids, names and ingredient names."""
    if not isinstance(text, str):
        raise ValueError(f"{label}: expected str")
    if text != trim_name(text) or text != text.strip():
        raise ValueError(f"{label}: surrounding whitespace in {text!r}")
    if not text:
        raise ValueError(f"{label}: blank")
    for ch in text:
        cat = unicodedata.category(ch)
        if cat in ("Cc", "Cf", "Cs", "Co", "Cn") or ch in "\"\\":
            raise ValueError(f"{label}: forbidden character U+{ord(ch):04X} in {text!r}")
    if all(unicodedata.category(ch)[0] in "MZ" for ch in text):
        raise ValueError(f"{label}: no visible character in {text!r}")
    if unicodedata.category(text[0])[0] == "M":
        raise ValueError(f"{label}: starts with a combining mark")
    return text


# ---------------------------------------------------------------------------------------------
# Records (manual __slots__: no __dict__, vars() raises TypeError)
# ---------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class SKU:
    __slots__ = ("sku_id", "name", "direct", "supplier_cc", "non_major", "free_from", "unknown")
    sku_id: str
    name: str
    direct: tuple
    supplier_cc: tuple
    non_major: tuple
    free_from: tuple
    unknown: bool

    def __post_init__(self):
        _text_ok(self.sku_id, "sku_id")
        _text_ok(self.name, "sku_name")
        if not isinstance(self.unknown, bool):
            raise ValueError("unknown must be bool")
        object.__setattr__(self, "direct", _ag_allergens(self.direct, "direct"))
        object.__setattr__(self, "supplier_cc", _ag_allergens(self.supplier_cc, "supplier_cc"))
        object.__setattr__(self, "free_from", _ag_allergens(self.free_from, "free_from"))
        object.__setattr__(self, "non_major", _ag_non_major(self.non_major))


@dataclass(frozen=True)
class Run:
    __slots__ = ("run_id", "line", "position", "sku", "label", "pal", "cleaning", "parents",
                 "rank")
    run_id: int
    line: str
    position: int
    sku: SKU
    label: tuple
    pal: tuple
    cleaning: tuple
    parents: tuple
    rank: int

    def __post_init__(self):
        _ag_int(self.run_id, "run_id")
        _text_ok(self.line, "line")
        _ag_int(self.position, "position")
        _ag_int(self.rank, "rank")
        _check_sku(self.sku)
        object.__setattr__(self, "label", _ag_allergens(self.label, "label"))
        object.__setattr__(self, "pal", _ag_allergens(self.pal, "pal"))
        _validate_cleaning(self.cleaning)
        object.__setattr__(self, "parents", tuple(
            _ag_int(p, "parent") for p in _ag_seq(self.parents, "parents")))


def _check_sku(s) -> SKU:
    """Boundary re-check of an SKU (also catches records built with ``object.__new__``)."""
    if not isinstance(s, SKU):
        raise ValueError("sku must be an SKU")
    try:
        fields = (s.sku_id, s.name, s.direct, s.supplier_cc, s.non_major, s.free_from, s.unknown)
    except AttributeError:
        raise ValueError("SKU has unset fields") from None
    sid, name, direct, cc, nm, ff, unk = fields
    _text_ok(sid, "sku_id")
    _text_ok(name, "sku_name")
    if not isinstance(unk, bool):
        raise ValueError("unknown must be bool")
    for v, label in ((direct, "direct"), (cc, "supplier_cc"), (ff, "free_from")):
        if not isinstance(v, tuple):
            raise ValueError(f"{label} must be a tuple")
        _ag_allergens(v, label)
    if not isinstance(nm, tuple):
        raise ValueError("non_major must be a tuple")
    _ag_non_major(nm)
    return s


def _check_run(r) -> Run:
    """Boundary re-check of a Run (also catches records built with ``object.__new__``)."""
    if not isinstance(r, Run):
        raise ValueError("runs must contain Run records")
    try:
        fields = (r.run_id, r.line, r.position, r.sku, r.label, r.pal, r.cleaning, r.parents,
                  r.rank)
    except AttributeError:
        raise ValueError("Run has unset fields") from None
    rid, line, pos, sku, label, pal, cleaning, parents, rank = fields
    _ag_int(rid, "run_id")
    _text_ok(line, "line")
    _ag_int(pos, "position")
    _ag_int(rank, "rank")
    _check_sku(sku)
    for v, lab in ((label, "label"), (pal, "pal")):
        if not isinstance(v, tuple):
            raise ValueError(f"{lab} must be a tuple")
        _ag_allergens(v, lab)
    _validate_cleaning(cleaning)
    if not isinstance(parents, tuple):
        raise ValueError("parents must be a tuple")
    for p in parents:
        _ag_int(p, "parent")
    return r


NONE = ("none",)
DRY_BRUSH = ("dry_brush",)
DEDICATED = ("dedicated",)


def wet_wash(cleared, swab_below_lod: bool) -> tuple:
    if not isinstance(swab_below_lod, bool):
        raise ValueError("swab_below_lod must be bool")
    return _validate_cleaning(("wet_wash", _ag_allergens(cleared, "cleared"), swab_below_lod))


def make_sku(sku_id, name, direct, supplier_cc=(), non_major=(), free_from=(),
             unknown=False) -> SKU:
    return SKU(sku_id, name, direct, supplier_cc, non_major, free_from, unknown)


def make_run(run_id, line, position, sku, cleaning=NONE, *, label=None, pal=(), parents=(),
             rank=0) -> Run:
    _check_sku(sku)
    _validate_cleaning(cleaning)
    lab = sku.direct if label is None else label
    return Run(run_id, line, position, sku, lab, pal, cleaning, parents, rank)


# ---------------------------------------------------------------------------------------------
# CSV validation
# ---------------------------------------------------------------------------------------------

def _split(cell: str) -> tuple:
    if cell == "":
        return ()
    parts = tuple(cell.split(";"))
    for p in parts:
        if p == "" or p != p.strip():
            raise ValueError(f"empty or padded list item in {cell!r}")
    return parts


def parse_allergen_csv_text(text: str) -> tuple:
    if not isinstance(text, str):
        raise ValueError("CSV text must be str")
    reader = csv.DictReader(io.StringIO(text, newline=""))
    if tuple(reader.fieldnames or ()) != CSV_HEADERS:
        raise ValueError(f"CSV headers must be exactly {CSV_HEADERS}")
    skus = []
    for row in reader:
        if None in row or any(v is None for v in row.values()):
            raise ValueError("ragged CSV row")
        direct, cc, ff = [], [], []
        for tok in _split(row["direct_allergens"]):
            direct.extend(parse_allergen(tok, allow_category=False))
        for tok in _split(row["supplier_cc"]):
            cc.extend(parse_allergen(tok, allow_category=False))
        for tok in _split(row["free_from_claims"]):
            ff.extend(parse_allergen(tok, allow_category=True))
        for seq, label in ((direct, "direct_allergens"), (cc, "supplier_cc"),
                           (ff, "free_from_claims")):
            if len(set(seq)) != len(seq):
                raise ValueError(f"duplicate allergen in {label} of {row['sku_id']!r}")
        non_major = _ag_non_major(_split(row["non_major_ingredients"]))
        skus.append(make_sku(row["sku_id"], row["sku_name"], direct, cc, non_major, ff))
    if not skus:
        raise ValueError("no SKUs")
    for attr in ("sku_id", "name"):
        seen = set()
        for s in skus:
            key = unicodedata.normalize("NFC", getattr(s, attr)).casefold()
            if key in seen:
                raise ValueError(f"duplicate {attr} after NFC/casefold: {getattr(s, attr)!r}")
            seen.add(key)
    for s in skus:
        if set(s.direct) & set(s.free_from):
            raise ValueError(f"{s.sku_id}: free-from claim contradicts a direct allergen")
    return tuple(skus)


def load_allergen_skus(path=CANON_CSV) -> tuple:
    with Path(path).open("r", encoding="utf-8", newline="") as handle:
        return parse_allergen_csv_text(handle.read())


def validate_allergen_csv(path=CANON_CSV) -> bool:
    load_allergen_skus(path)
    return True


TN = category_members("tree_nut")
FROZEN_ALLERGEN_SKUS = (
    SKU("SKU0", "oat_coconut_bar", (), (), ("rolled_oats", "shredded_coconut", "date_paste"),
        TN + ("peanut", "sesame"), False),
    SKU("SKU1", "milk_whey_bar", ("milk",), (), ("rolled_oats", "honey"),
        TN + ("peanut", "sesame"), False),
    SKU("SKU2", "almond_whey_bar", ("milk", "tree_nut:almond"), (), ("rolled_oats", "inulin"),
        ("peanut", "sesame"), False),
    SKU("SKU3", "walnut_whey_bar", ("milk", "tree_nut:walnut"), (),
        ("rolled_oats", "maple_syrup"), ("peanut", "sesame"), False),
    SKU("SKU4", "peanut_almond_whey_bar", ("milk", "tree_nut:almond", "peanut"), (),
        ("rolled_oats", "cocoa"), ("sesame",), False),
    SKU("SKU5", "sesame_trail_bar", ("milk", "tree_nut:almond", "peanut", "soybean", "sesame"),
        (), ("rolled_oats", "honey"), (), False),
    SKU("SKU6", "egg_wheat_milk_bar", ("milk", "egg", "wheat"), (), ("cane_sugar", "vanilla"),
        TN + ("peanut", "sesame"), False),
)

# ---------------------------------------------------------------------------------------------
# Exact mirror of the Lean checker
# ---------------------------------------------------------------------------------------------

def _runs(runs) -> tuple:
    rs = _ag_seq(runs, "runs")
    for r in rs:
        _check_run(r)
    return rs


def _skus(skus) -> tuple:
    ss = _ag_seq(skus, "skus")
    for s in ss:
        _check_sku(s)
    return ss


def is_effective_wash(c) -> bool:
    _validate_cleaning(c)
    return c[0] == "wet_wash" and c[2] is True


def direct_of(r):
    return () if r.sku.unknown else r.sku.direct


def supplier_of(r):
    return () if r.sku.unknown else r.sku.supplier_cc


def unknown_of(r):
    return ((),) if r.sku.unknown else ()


def lookup_run(runs, rid):
    for r in runs:
        if r.run_id == rid:
            return r
    return None


def ordered_unique(xs) -> tuple:
    return tuple(dict.fromkeys(xs))


def closure_aux(runs, sel, n, r) -> tuple:
    """Lean ``closureAux`` with fuel ``n``, memoized on (parent id, remaining fuel) and
    de-duplicated (set-equal to the Lean list), so diamond and duplicate-parent DAGs stay
    linear instead of doubling per level (P9-G02)."""
    index = {}
    for x in runs:
        index.setdefault(x.run_id, x)
    memo = {}

    def go(x, k):
        if k == 0:
            return ordered_unique(sel(x))
        out = list(sel(x))
        for pid in x.parents:
            key = (pid, k - 1)
            if key not in memo:
                p = index.get(pid)
                memo[key] = go(p, k - 1) if p is not None else ()
            out.extend(memo[key])
        return ordered_unique(out)

    return go(r, n)


def effective_direct(runs, r):
    return closure_aux(runs, direct_of, r.rank + 1, r)


def effective_supplier_cc(runs, r):
    return closure_aux(runs, supplier_of, r.rank + 1, r)


def effective_unknown(runs, r) -> bool:
    return len(closure_aux(runs, unknown_of, r.rank + 1, r)) > 0


def check_rework_graph_valid(runs) -> bool:
    runs = _runs(runs)
    ids = [r.run_id for r in runs]
    if len(set(ids)) != len(ids):
        return False
    for r in runs:
        if len(set(r.parents)) != len(r.parents):
            return False
        for pid in r.parents:
            p = lookup_run(runs, pid)
            if p is None or not p.rank < r.rank:
                return False
    return True


def check_same_line_rework_causal(runs) -> bool:
    runs = _runs(runs)
    for r in runs:
        for pid in r.parents:
            p = lookup_run(runs, pid)
            if p is not None and p.line == r.line and not p.position < r.position:
                return False
    return True


def combined_edges(runs) -> tuple:
    """Lean ``combinedEdges`` (WR-01): same-line order edges, then resolved rework edges."""
    runs = _runs(runs)
    out = [(u.run_id, v.run_id) for u in runs for v in runs
           if u.line == v.line and u.position < v.position]
    for r in runs:
        for pid in r.parents:
            p = lookup_run(runs, pid)
            if p is not None:
                out.append((p.run_id, r.run_id))
    return tuple(out)


def combined_ranks(runs) -> tuple:
    """Lean ``combinedRanks``: Kahn peel with fuel ``len(runs) + 1``; ids on a cycle stay
    unassigned."""
    runs = _runs(runs)
    es = combined_edges(runs)
    rem = [r.run_id for r in runs]
    acc = []
    k = 0
    for _ in range(len(runs) + 1):
        ready = [v for v in rem if not any(b == v and a in rem for a, b in es)]
        if not ready:
            break
        rem = [v for v in rem if v not in ready]
        acc.extend((v, k) for v in ready)
        k += 1
    return tuple(acc)


def rank_of(ranks, rid) -> int:
    for a, k in ranks:
        if a == rid:
            return k
    return 0


def check_causal_times(runs, t) -> bool:
    """Lean ``checkCausalTimes``: ``t`` strictly increases along every rework and same-line
    order edge."""
    runs = _runs(runs)
    for r in runs:
        for pid in r.parents:
            p = lookup_run(runs, pid)
            if p is not None and not t(p.run_id) < t(r.run_id):
                return False
    return all(not (u.line == v.line and u.position < v.position) or t(u.run_id) < t(v.run_id)
               for u in runs for v in runs)


def check_combined_acyclic(runs) -> bool:
    """Lean ``checkCombinedAcyclic`` (WR-01): one discrete happens-before order exists across
    same-line production order and (cross-line) rework ancestry together."""
    runs = _runs(runs)
    ranks = combined_ranks(runs)
    return check_causal_times(runs, lambda rid: rank_of(ranks, rid))


def subset(xs, ys) -> bool:
    return all(a in ys for a in xs)


def disjoint(xs, ys) -> bool:
    return all(a not in ys for a in xs)


def set_eq(xs, ys) -> bool:
    return subset(xs, ys) and subset(ys, xs)


# Line state: (unmitigated residue, possible cross-contact residue, below-LOD history,
# exposed unknown), as Lean ``LineState``.
EMPTY_STATE = ((), (), (), False)


def _ag_state(st) -> tuple:
    if not isinstance(st, tuple) or len(st) != 4 or not isinstance(st[3], bool):
        raise ValueError("line state must be (residue, possible_cc, below_lod, exposed_unknown)")
    for v, label in zip(st[:3], ("residue", "possible_cc", "below_lod")):
        if not isinstance(v, tuple):
            raise ValueError(f"{label} must be a tuple")
        _ag_allergens(v, label)
    return st


def step_cleaning(st, act):
    res, poss, below, unk = st
    if is_effective_wash(act):
        cleared = act[1]
        return (tuple(a for a in res if a not in cleared),
                tuple(a for a in poss if a not in cleared),
                below + tuple(a for a in res if a in cleared)
                + tuple(a for a in poss if a in cleared), unk)
    return st


def unresolved_supplier_cc(runs, r) -> tuple:
    """Lean ``unresolvedSupplierCC``: supplier CC not already an effective direct allergen."""
    eff = effective_direct(runs, r)
    return tuple(a for a in effective_supplier_cc(runs, r) if a not in eff)


def unresolved_possible_exposure(runs, st, r) -> tuple:
    """Lean ``unresolvedPossibleExposure``: supplier CC plus equipment possible CC, minus the
    run's effective direct allergens (P9-GATE3-R01)."""
    eff = effective_direct(runs, r)
    return tuple(a for a in effective_supplier_cc(runs, r) + st[1] if a not in eff)


def check_label_consistent(runs, r) -> bool:
    """Lean ``checkLabelConsistent``, including WR-09 (Bryan Decision 1): "Contains" and "may
    contain" are disjoint, and "Contains" names only effective direct allergens."""
    eff = effective_direct(runs, r)
    return (disjoint(r.sku.free_from, r.label + r.pal) and disjoint(r.pal, eff)
            and subset(unresolved_supplier_cc(runs, r), r.pal)
            and disjoint(r.label, r.pal) and subset(r.label, eff))


def check_cross_contact_safe(runs, st, r) -> bool:
    """Independent of ``r.label`` and ``r.pal``."""
    res, poss, below, unk = st
    eff = effective_direct(runs, r)
    return (not effective_unknown(runs, r) and not unk and subset(res, eff)
            and disjoint(r.sku.free_from,
                         eff + effective_supplier_cc(runs, r) + res + poss + below))


def check_run_compliant(runs, st, r) -> bool:
    res, poss, below, unk = st
    eff = effective_direct(runs, r)
    return (not effective_unknown(runs, r) and not unk and subset(eff, r.label)
            and subset(res, eff)
            and disjoint(r.sku.free_from,
                         eff + effective_supplier_cc(runs, r) + res + poss + below)
            and subset(unresolved_possible_exposure(runs, st, r), r.pal)
            and check_label_consistent(runs, r))


def after_run(runs, st, r):
    res, poss, below, unk = st
    return (res + effective_direct(runs, r), poss + effective_supplier_cc(runs, r), below,
            unk or effective_unknown(runs, r))


def check_line_from(runs, st, xs) -> bool:
    runs, st, xs = _runs(runs), _ag_state(st), _runs(xs)
    for r in xs:
        st1 = step_cleaning(st, r.cleaning)
        if not check_run_compliant(runs, st1, r):
            return False
        st = after_run(runs, st1, r)
    return True


def line_runs(runs, ln):
    return tuple(r for r in runs if r.line == ln)


def check_positions_increasing(xs) -> bool:
    return all(a.position < b.position for a, b in zip(xs, xs[1:]))


def final_line_state(runs, st0, xs):
    """Lean ``finalLineState``: the line state at the end of a shift."""
    runs, xs, st = _runs(runs), _runs(xs), _ag_state(st0)
    for r in xs:
        st = after_run(runs, step_cleaning(st, r.cleaning), r)
    return st


def check_schedule_inputs_valid(runs) -> bool:
    runs = _runs(runs)
    return (check_rework_graph_valid(runs)
            and all(not effective_unknown(runs, r) for r in runs)
            and all(check_positions_increasing(line_runs(runs, r.line)) for r in runs)
            and check_same_line_rework_causal(runs)
            and check_combined_acyclic(runs))


def evaluate_line_schedule_from(runs, st0, ln) -> str:
    """Lean ``evaluateLineScheduleFrom``: one line from an explicit start state."""
    runs, st0 = _runs(runs), _ag_state(st0)
    _text_ok(ln, "line")
    if not check_schedule_inputs_valid(runs):
        return "invalid"
    return "verified" if check_line_from(runs, st0, line_runs(runs, ln)) else "indeterminate"


def check_schedule_safe(runs) -> bool:
    runs = _runs(runs)
    return check_schedule_inputs_valid(runs) and all(
        check_line_from(runs, EMPTY_STATE, line_runs(runs, r.line)) for r in runs)


def evaluate_schedule(runs) -> str:
    runs = _runs(runs)
    if not check_schedule_inputs_valid(runs):
        return "invalid"
    return "verified" if check_schedule_safe(runs) else "indeterminate"


def changeover_wash_count(runs) -> int:
    return sum(1 for r in _runs(runs) if is_effective_wash(r.cleaning))


def incomparable(s, t) -> bool:
    return not subset(s, t) and not subset(t, s)


def check_antichain(K) -> bool:
    K = _ag_seq(K, "antichain")
    return all(incomparable(K[i], K[j]) for i in range(len(K)) for j in range(i + 1, len(K)))


def check_antichain_covered(runs, K) -> bool:
    runs = _runs(runs)
    K = _ag_seq(K, "antichain")
    return all(any(set_eq(s, effective_direct(runs, r)) for r in runs) for s in K)


def check_single_line(runs) -> bool:
    runs = _runs(runs)
    return all(r.line == runs[0].line for r in runs[1:])


def evaluate_schedule_with_antichain(max_washes, runs, K) -> str:
    max_washes = _ag_int(max_washes, "max_washes")
    runs = _runs(runs)
    K = tuple(_ag_allergens(s, "antichain set") for s in _ag_seq(K, "antichain"))
    if not check_schedule_inputs_valid(runs) or not check_single_line(runs) \
            or not check_antichain(K):
        return "invalid"
    if check_antichain_covered(runs, K) and max_washes + 1 < len(K):
        return "infeasible"
    if check_schedule_safe(runs) and changeover_wash_count(runs) <= max_washes:
        return "verified"
    return "indeterminate"


def check_nine_bit_line(xs) -> bool:
    """Mirror of Lean ``checkNineBitLineFrom []``."""
    res = ()
    for r in _runs(xs):
        cats = tuple(category_of(a) for a in direct_of(r))
        if is_effective_wash(r.cleaning):
            cleared = {category_of(a) for a in r.cleaning[1]}
            res = tuple(c for c in res if c not in cleared)
        label_cats = {category_of(a) for a in r.label}
        if not all(c in cats for c in res) or not all(c in label_cats for c in cats):
            return False
        res = res + cats
    return True


def run_state_before(runs, r):
    """Line state just before the run equal (whole record, P9-G01) to ``r``; None if absent."""
    runs, r = _runs(runs), _check_run(r)
    st = EMPTY_STATE
    for x in line_runs(runs, r.line):
        st1 = step_cleaning(st, x.cleaning)
        if x == r:
            return st1
        st = after_run(runs, st1, x)
    return None


def check_strict_dedicated_free(runs, r) -> bool:
    runs, r = _runs(runs), _check_run(r)
    if not (check_schedule_inputs_valid(runs)
            and check_line_from(runs, EMPTY_STATE, line_runs(runs, r.line))):
        return False
    st = run_state_before(runs, r)
    return st is not None and st[0] == () and st[1] == () and st[2] == () and not st[3]


def check_strict_dedicated_safe(runs) -> bool:
    runs = _runs(runs)
    return check_schedule_safe(runs) and all(
        check_strict_dedicated_free(runs, r) for r in runs if r.cleaning == DEDICATED)


def check_line_b_allergen_free(runs) -> bool:
    """Conservative internal plant policy (P9-05): Line_B runs have no effective direct or
    supplier CC, whether or not marked dedicated. Modeled schedule dedication only; validated
    physical facility segregation is a trusted premise outside the model."""
    runs = _runs(runs)
    return all(r.line != "Line_B" or (effective_direct(runs, r) == ()
                                      and effective_supplier_cc(runs, r) == ()) for r in runs)


def check_covers_catalog(catalog, runs) -> bool:
    catalog, runs = _skus(catalog), _runs(runs)
    return all(any(r.sku == s for r in runs) for s in catalog)


DESIGNATED_LINES = ("Line_A", "Line_B")


def check_designated_inputs(runs) -> bool:
    runs = _runs(runs)
    names_ok = all(trim_name(x) == x and x != "" for r in runs for x in (r.sku.sku_id, r.sku.name))
    consistent = all((a.sku.sku_id != b.sku.sku_id or a.sku == b.sku)
                     and (a.sku.name != b.sku.name or a.sku == b.sku) for a in runs for b in runs)
    return (all(r.line in DESIGNATED_LINES for r in runs) and names_ok and consistent
            and all(not r.sku.unknown for r in runs) and check_schedule_inputs_valid(runs))


def check_designated_plant_schedule(runs) -> bool:
    runs = _runs(runs)
    return (check_designated_inputs(runs) and check_strict_dedicated_safe(runs)
            and check_line_b_allergen_free(runs))


def evaluate_designated_plant_schedule(runs) -> str:
    runs = _runs(runs)
    if not check_designated_inputs(runs):
        return "invalid"
    return ("verified" if check_strict_dedicated_safe(runs) and check_line_b_allergen_free(runs)
            else "indeterminate")


def check_is_frozen_catalog(skus) -> bool:
    return _skus(skus) == FROZEN_ALLERGEN_SKUS


def check_frozen_allergen_schedule(runs) -> bool:
    runs = _runs(runs)
    return check_designated_plant_schedule(runs) and all(
        r.sku in FROZEN_ALLERGEN_SKUS for r in runs)


def evaluate_frozen_allergen_schedule(runs) -> str:
    runs = _runs(runs)
    if not (check_designated_inputs(runs) and all(r.sku in FROZEN_ALLERGEN_SKUS for r in runs)):
        return "invalid"
    return ("verified" if check_strict_dedicated_safe(runs) and check_line_b_allergen_free(runs)
            else "indeterminate")


# ---------------------------------------------------------------------------------------------
# Dilworth solver: maximum antichain and minimum chain cover
# ---------------------------------------------------------------------------------------------

def max_antichain(skus) -> tuple:
    """Largest set of SKUs with pairwise incomparable direct sets (brute force, n <= 16);
    ties broken by the first subset in combination order."""
    skus = _ag_seq(skus, "skus")
    if len(skus) > 16:
        raise ValueError("max_antichain: too many SKUs for exhaustive search")
    for k in range(len(skus), 0, -1):
        for combo in itertools.combinations(range(len(skus)), k):
            sets = [skus[i].direct for i in combo]
            if check_antichain(sets):
                return tuple(skus[i] for i in combo)
    return ()


def _strictly_below(a: SKU, b: SKU, ia: int, ib: int) -> bool:
    sa, sb = set(a.direct), set(b.direct)
    return sa < sb or (sa == sb and ia < ib)


def min_chain_cover(skus) -> tuple:
    """Minimum chain decomposition by maximum bipartite matching (Dilworth / Fulkerson)."""
    skus = _ag_seq(skus, "skus")
    n = len(skus)
    match_r = [-1] * n

    def augment(u, seen):
        for v in range(n):
            if v not in seen and _strictly_below(skus[u], skus[v], u, v):
                seen.add(v)
                if match_r[v] == -1 or augment(match_r[v], seen):
                    match_r[v] = u
                    return True
        return False

    for u in range(n):
        augment(u, set())
    succ = {match_r[v]: v for v in range(n) if match_r[v] != -1}
    heads = [u for u in range(n) if u not in set(succ.values())]
    chains = []
    for h in heads:
        chain, u = [h], h
        while u in succ:
            u = succ[u]
            chain.append(u)
        chains.append(tuple(skus[i] for i in chain))
    return tuple(chains)


def greedy_wash_schedule(order, line="Line_A") -> tuple:
    """Runs in the given SKU order, no rework (WR-08). Tracks confirmed residue and possible
    (supplier) cross-contact carried on the equipment. Before a run, a passing wet wash clears
    the residue the run does not contain and the possible cross-contact that collides with the
    run's free-from claims; no wash when neither is needed. Each run is labeled "Contains"
    exactly its direct allergens and "may contain" exactly its unresolved possible exposure
    (supplier plus carried possible cross-contact, minus direct), as Lean ``palWitness``.
    Below-LOD history left by washes is checked downstream by the schedule evaluators."""
    order = _skus(order)
    runs, residue, poss = [], (), ()
    for pos, s in enumerate(order):
        cleaning = NONE
        bad_res = tuple(dict.fromkeys(a for a in residue if a not in s.direct))
        bad_poss = tuple(dict.fromkeys(a for a in poss if a in s.free_from))
        if bad_res or bad_poss:
            cleared = tuple(dict.fromkeys(bad_res + bad_poss))
            cleaning = wet_wash(cleared, True)
            residue = tuple(a for a in residue if a not in cleared)
            poss = tuple(a for a in poss if a not in cleared)
        pal = tuple(dict.fromkeys(a for a in s.supplier_cc + poss if a not in s.direct))
        runs.append(make_run(pos, line, pos, s, cleaning, label=s.direct, pal=pal))
        residue = residue + s.direct
        poss = tuple(dict.fromkeys(poss + s.supplier_cc))
    return tuple(runs)


def optimal_single_line_schedule(skus, line="Line_A"):
    """Minimum-wash safe single-line schedule by exhaustive search over orders (n <= 8), with
    greedy changeover washes. Stops as soon as the Dilworth lower bound (largest antichain
    minus one) is met, so a returned schedule with that many washes is optimal. A minimum chain
    cover alone is not enough: free-from claims are checked against below-LOD history, so some
    chain orders are unsafe.

    Returns ``None`` when no greedy single-line, no-rework wash schedule passes: a search
    failure, not a proof of infeasibility (only Lean ``evaluateScheduleWithAntichain`` and the
    impossibility theorems prove that). Washes are counted, so ties keep the first order."""
    skus = _skus(skus)
    if len(skus) > 8:
        raise ValueError("optimal_single_line_schedule: too many SKUs for exhaustive search")
    bound = max(len(max_antichain(skus)) - 1, 0)
    best = None
    for order in itertools.permutations(skus):
        runs = greedy_wash_schedule(order, line)
        if check_schedule_safe(runs):
            if best is None or changeover_wash_count(runs) < changeover_wash_count(best):
                best = runs
                if changeover_wash_count(best) == bound:
                    break
    return best


# ---------------------------------------------------------------------------------------------
# Benchmarks (SPEC.md §13.3)
# ---------------------------------------------------------------------------------------------

def sku_map(skus) -> MappingProxyType:
    return MappingProxyType({s.sku_id: s for s in _skus(skus)})


def seq_runs(skus, plan, line="Line_A", start=0):
    """``plan``: iterable of (sku_id, cleaning)."""
    m = sku_map(skus)
    return tuple(make_run(start + i, line, i, m[sid], c)
                 for i, (sid, c) in enumerate(_ag_seq(plan, "plan")))


W = "tree_nut:walnut"


def _benchmark_catalog(skus) -> tuple:
    """Materialize once; the benchmarks need exactly SKU0..SKU6 in order."""
    skus = _skus(skus)
    if len(skus) != 7 or tuple(s.sku_id for s in skus) != tuple(f"SKU{i}" for i in range(7)):
        raise ValueError("Phase 9 benchmarks need exactly SKU0..SKU6 in order")
    return skus


def benchmarks(skus) -> MappingProxyType:
    skus = _benchmark_catalog(skus)
    m = sku_map(skus)
    d = {}
    d["b1"] = seq_runs(skus, [(s, NONE) for s in ("SKU0", "SKU1", "SKU2", "SKU4", "SKU5")])
    d["catalog6"] = seq_runs(skus, [(f"SKU{i}", NONE) for i in range(6)])
    d["catalog7"] = seq_runs(skus, [(f"SKU{i}", NONE) for i in range(7)])
    d["b2opt"] = seq_runs(skus, [("SKU0", NONE), ("SKU1", NONE), ("SKU3", NONE),
                                 ("SKU2", wet_wash((W,), True)), ("SKU4", NONE),
                                 ("SKU5", NONE)])
    d["b2ninebit"] = seq_runs(skus, [(s, NONE) for s in
                                     ("SKU0", "SKU1", "SKU3", "SKU2", "SKU4", "SKU5")])
    d["b3opt"] = seq_runs(skus, [("SKU0", NONE), ("SKU1", NONE), ("SKU6", NONE),
                                 ("SKU3", wet_wash(("egg", "wheat"), True)),
                                 ("SKU2", wet_wash((W,), True)), ("SKU4", NONE),
                                 ("SKU5", NONE)])
    s4 = m["SKU4"]
    d["b4"] = (
        make_run(0, "Line_A", 0, m["SKU5"]),
        make_run(1, "Line_A", 1, s4, label=s4.direct + ("soybean", "sesame"), parents=(0,),
                 rank=1),
        make_run(2, "Line_A", 2, m["SKU2"], parents=(1,), rank=2),
    )
    d["b5cycle"] = (make_run(0, "Line_A", 0, m["SKU1"], parents=(1,), rank=0),
                    make_run(1, "Line_A", 1, m["SKU1"], parents=(0,), rank=1))
    unk = SKU("SKU_U", "undocumented_lot", (), (), ("rolled_oats",), (), True)
    d["b5unknown"] = (make_run(0, "Line_A", 0, unk),)
    d["b5pal"] = (make_run(0, "Line_A", 0, m["SKU3"]),
                  make_run(1, "Line_A", 1, m["SKU2"], pal=(W,)))
    d["b5dry"] = seq_runs(skus, [("SKU3", NONE), ("SKU2", DRY_BRUSH)])
    d["b5failed"] = seq_runs(skus, [("SKU3", NONE), ("SKU2", wet_wash((W,), False))])
    d["b5passed"] = seq_runs(skus, [("SKU3", NONE), ("SKU2", wet_wash((W,), True))])
    s5 = m["SKU5"]
    d["b5clash"] = (make_run(0, "Line_A", 0, s5),
                    make_run(1, "Line_A", 1, m["SKU2"], label=s5.direct, parents=(0,), rank=1))
    d["b6"] = seq_runs(skus, [("SKU0", NONE)])
    d["b7dedicated"] = (make_run(0, "Line_B", 0, m["SKU0"], DEDICATED),)
    d["b7milk"] = seq_runs(skus, [("SKU1", NONE), ("SKU0", wet_wash(("milk",), True))])
    d["b7walnut"] = seq_runs(skus, [("SKU3", NONE), ("SKU0", wet_wash(("milk", W), True))])
    d["K2"] = (m["SKU2"].direct, m["SKU3"].direct)
    d["K3"] = (m["SKU2"].direct, m["SKU3"].direct, m["SKU6"].direct)
    return MappingProxyType(d)


def verify_benchmarks(skus) -> MappingProxyType:
    """Every Phase 9 benchmark, re-checked in the mirror. Raises AssertionError on any miss.
    Tier 3 (frozen catalog) verdicts are required only when ``skus`` is the frozen catalog;
    a custom catalog must instead fail Tier 3 and pass Tier 2."""
    skus = _benchmark_catalog(skus)
    b = benchmarks(skus)
    m = sku_map(skus)
    out = {}

    def need(cond, msg):
        if not cond:
            raise AssertionError(f"Phase 9 benchmark failed: {msg}")

    need(evaluate_schedule(b["b1"]) == "verified" and changeover_wash_count(b["b1"]) == 0, "B1")
    need(check_antichain(b["K2"]) and check_antichain(b["K3"]), "K2/K3 antichains")
    need(evaluate_schedule_with_antichain(0, b["catalog6"], b["K2"]) == "infeasible", "B2 0-wash")
    need(evaluate_schedule_with_antichain(1, b["b2opt"], b["K2"]) == "verified"
         and changeover_wash_count(b["b2opt"]) == 1, "B2 1-wash")
    need(check_nine_bit_line(b["b2ninebit"]) and changeover_wash_count(b["b2ninebit"]) == 0
         and evaluate_schedule(b["b2ninebit"]) == "indeterminate", "B2 9-bit")
    need(evaluate_schedule_with_antichain(1, b["catalog7"], b["K3"]) == "infeasible", "B3 1-wash")
    need(evaluate_schedule_with_antichain(2, b["b3opt"], b["K3"]) == "verified"
         and changeover_wash_count(b["b3opt"]) == 2, "B3 2-wash")
    r2 = b["b4"][2]
    need(evaluate_schedule(b["b4"]) == "indeterminate" and "sesame" in
         effective_direct(b["b4"], r2) and "sesame" not in r2.label, "B4")
    need(evaluate_schedule(b["b5cycle"]) == "invalid", "B5 cycle")
    need(evaluate_schedule(b["b5unknown"]) == "invalid", "B5 unknown")
    for key in ("b5pal", "b5dry", "b5failed", "b5clash"):
        need(evaluate_schedule(b[key]) == "indeterminate", key)
    need(evaluate_schedule(b["b5passed"]) == "verified", "B5 passing-swab control")
    need(evaluate_schedule(b["b6"]) == "verified" and changeover_wash_count(b["b6"]) == 0
         and "shredded_coconut" in m["SKU0"].non_major and m["SKU0"].direct == (), "B6")
    ded = b["b7dedicated"]
    need(check_strict_dedicated_safe(ded) and check_strict_dedicated_free(ded, ded[0]), "B7 Line_B")
    milk = b["b7milk"]
    need(check_schedule_safe(milk) and not check_strict_dedicated_free(milk, milk[1])
         and "milk" in run_state_before(milk, milk[1])[2], "B7 Line_A milk")
    need(evaluate_schedule(b["b7walnut"]) == "indeterminate", "B7 walnut vs tree-nut-free")
    frozen = check_is_frozen_catalog(skus)
    for key in ("b1", "b2opt", "b3opt", "b6", "b7dedicated", "b7milk"):
        need(evaluate_designated_plant_schedule(b[key]) == "verified", f"Tier 2 {key}")
        pinned = frozen or all(r.sku in FROZEN_ALLERGEN_SKUS for r in b[key])
        need(evaluate_frozen_allergen_schedule(b[key]) == ("verified" if pinned else "invalid"),
             f"Tier 3 {key}")
    if not frozen:
        need(not all(evaluate_frozen_allergen_schedule(b[key]) == "verified"
                     for key in ("b1", "b2opt", "b3opt", "b6", "b7dedicated", "b7milk")),
             "a custom catalog must fail Tier 3 on some benchmark")
    # Dilworth certificates for the optimal wash counts.
    six, seven = tuple(skus[:6]), tuple(skus[:7])
    need(len(max_antichain(six)) == 2 and len(min_chain_cover(six)) == 2, "Dilworth 6")
    need(len(max_antichain(seven)) == 3 and len(min_chain_cover(seven)) == 3, "Dilworth 7")
    opt6, opt7 = optimal_single_line_schedule(six), optimal_single_line_schedule(seven)
    need(opt6 is not None and changeover_wash_count(opt6) == 1, "solver 6")
    need(opt7 is not None and changeover_wash_count(opt7) == 2, "solver 7")
    out["max_antichain_6"] = tuple(s.sku_id for s in max_antichain(six))
    out["max_antichain_7"] = tuple(s.sku_id for s in max_antichain(seven))
    return MappingProxyType(out)


# ---------------------------------------------------------------------------------------------
# Lean emission
# ---------------------------------------------------------------------------------------------

def lean_str(text: str) -> str:
    """Lean string literal (same escaping as the Phase 6-8.1 emitter)."""
    out = []
    for ch in text:
        o = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif o < 0x20 or 0x7F <= o <= 0xFF:
            out.append(f"\\x{o:02x}")
        elif 0xFF < o <= 0xFFFF:
            out.append(f"\\u{o:04x}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_free_from(ff: tuple) -> str:
    """Render free-from claims, folding complete species categories into ``categoryMembers``."""
    parts, rest = [], list(ff)
    for cat in CATEGORIES:
        members = category_members(cat)
        if cat in SPECIES and all(a in rest for a in members):
            parts.append(f"categoryMembers .{LEAN_CATEGORY[cat]}")
            rest = [a for a in rest if a not in members]
    if rest or not parts:
        parts.append(lean_allergen_list(rest))
    return " ++ ".join(parts)


def lean_sku(s: SKU) -> str:
    _check_sku(s)
    prof = ".unknown" if s.unknown else (
        f".declared {lean_allergen_list(s.direct)} {lean_allergen_list(s.supplier_cc)}")
    nm = "[" + ", ".join(lean_str(x) for x in s.non_major) + "]"
    return (f"⟨{lean_str(s.sku_id)}, {lean_str(s.name)}, {prof},\n    {nm},\n"
            f"    {lean_free_from(s.free_from)}⟩")


def lean_cleaning(c) -> str:
    _validate_cleaning(c)
    if c == NONE:
        return ".none"
    if c == DRY_BRUSH:
        return ".dryBrush"
    if c == DEDICATED:
        return ".dedicatedLine"
    return f"(.validatedWetWash {lean_allergen_list(c[1])} {'true' if c[2] else 'false'})"


def lean_run(r: Run, catalog) -> str:
    """``catalog``: mapping sku_id -> (Lean name, SKU)."""
    _check_run(r)
    entry = catalog.get(r.sku.sku_id)
    if entry is None or entry[1] != r.sku:
        raise ValueError(f"run {r.run_id} uses a SKU outside the emitted catalog")
    sk = entry[0]
    label = "(skuDirect " + sk + ")" if r.label == r.sku.direct else lean_allergen_list(r.label)
    return (f"⟨{r.run_id}, {lean_str(r.line)}, {r.position}, {sk}, {label}, "
            f"{lean_allergen_list(r.pal)}, {lean_cleaning(r.cleaning)}, "
            f"[{', '.join(str(p) for p in r.parents)}], {r.rank}⟩")


def lean_runs(runs, catalog) -> str:
    return "[\n  " + ",\n  ".join(lean_run(r, catalog) for r in _runs(runs)) + "]"


LEAN_TEMPLATE_P9 = r'''-- GENERATED by python/allergen_verify.py --emit-phase9 from @@provenance@@.
-- Do not edit by hand. Phase 9 (SPEC.md §13, Option 9B): AllergenGraph benchmarks B1-B7 on the
-- zero-import module `AllergenGraph.lean`. Taxonomy: 21 U.S.C. § 343(w) (FALCPA; sesame under
-- the FASTER Act 2021) with FDA's Final Guidance, Edition 5 (Jan 2025): 12 recognized tree
-- nuts, coconut not a major tree nut (declared by common name under 21 CFR § 101.4).
-- Six levels, kept separate: (1) 21 U.S.C. § 343(w) direct and rework declaration; (2) 21 U.S.C.
-- § 343(a) truthful labels (free-from, "may contain"); (3) 21 CFR § 117.135(c)(2)(i)/(ii) and
-- (c)(3) cross-contact, labeling and sanitation controls; (4) 21 CFR § 101.4(a) ordinary
-- ingredient names (coconut); (5) FDA Final Guidance Edition 5 (non-binding); (6) conservative
-- internal plant policy (Line_B major-allergen-free as modeled schedule dedication, not
-- validated physical segregation; strict dedicated line; zero-tolerance free-from versus
-- below-LOD history; unresolved possible exposure carries "may contain").
-- Precautionary labeling in three senses, kept apart: voluntary FDA PAL (Edition 5,
-- D.11-D.15); the conservative internal labeling policy; and independent hazard assessment and
-- 21 CFR § 117.135 preventive controls (not modeled). A "may contain" statement alone is not
-- proof of adequate physical risk control. Actual allergen transfer, facility segregation,
-- adulteration and statutory misbranding determinations lie outside the formal model.
-- Trusted, not proved: swab limit of detection and swab-site selection; supplier allergen COA
-- and master BOM fidelity, including protein derivatives, FDA Seafood List species names and
-- 21 U.S.C. § 321(qq)(2)(A)-(B) highly refined oil / petition exemptions; adherence to validated
-- sanitation SOPs; a clean line at the start of each evaluated shift unless shifts are chained
-- with `finalLineState`; below-LOD concentration across rework; clinical eliciting doses;
-- non-U.S. allergen lists. The SKU rows in data/allergen_skus.csv are synthetic benchmark
-- specifications.
-- Free-from claims at category level ("tree_nut") cover every recognized species of that
-- category (`categoryMembers`).
import RobustFormulation.AllergenGraph

namespace RobustFormulation.Phase9Witnesses
open RobustFormulation.AllergenGraph

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Declared direct allergens of an SKU (empty for `.unknown`). -/
def skuDirect (s : AllergenSKU) : List Allergen :=
  match s.profile with
  | .declared d _ => d
  | .unknown => []

@@sku_defs@@

/-- The frozen 7-SKU catalog, in CSV order. -/
def skus7 : List AllergenSKU := @@skus7@@

/-- An undocumented ingredient lot (B5): its profile is `.unknown`. -/
def skuUnknown : AllergenSKU :=
  @@sku_unknown@@

/-! ## Tier 3: frozen catalog -/

/-- Tier 2 designated checks (strict dedicated-line semantics and the `Line_B`
    major-allergen-free policy included) plus: every run uses an SKU of the frozen catalog
    `skus7`. -/
def checkFrozenAllergenSchedule (runs : List ProductionRun) : Bool :=
  checkDesignatedPlantSchedule runs && runs.all (fun r => decide (r.sku ∈ skus7))

def evaluateFrozenAllergenSchedule (runs : List ProductionRun) : AllergenVerdict :=
  if !(checkDesignatedInputs runs && runs.all (fun r => decide (r.sku ∈ skus7))) then .invalid
  else if checkStrictDedicatedSafe runs && checkLineBAllergenFree runs then .verified
  else .indeterminate

theorem checkFrozenAllergenSchedule_sound {runs : List ProductionRun}
    (h : checkFrozenAllergenSchedule runs = true) :
    ScheduleSafe runs ∧ (∀ r ∈ runs, r.line ∈ designatedLines) ∧
    (∀ r ∈ runs, r.sku ∈ skus7) ∧ StrictDedicatedSafe runs ∧
    (∀ r ∈ runs, r.line = "Line_B" →
      effectiveDirect runs r = [] ∧ effectiveSupplierCC runs r = []) := by
  simp only [checkFrozenAllergenSchedule, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  have hd := checkDesignatedPlantSchedule_sound h.1
  exact ⟨hd.1, hd.2.1, h.2, hd.2.2.2.1, hd.2.2.2.2⟩

theorem evaluateFrozenAllergenSchedule_sound {runs : List ProductionRun}
    (h : evaluateFrozenAllergenSchedule runs = .verified) :
    checkFrozenAllergenSchedule runs = true := by
  unfold evaluateFrozenAllergenSchedule at h
  unfold checkFrozenAllergenSchedule checkDesignatedPlantSchedule
  cases h1 : checkDesignatedInputs runs <;>
  cases h2 : runs.all (fun r => decide (r.sku ∈ skus7)) <;>
  cases h3 : (checkStrictDedicatedSafe runs && checkLineBAllergenFree runs) <;> simp_all

theorem evaluateFrozenAllergenSchedule_verified_sound {runs : List ProductionRun}
    (h : evaluateFrozenAllergenSchedule runs = .verified) :
    ScheduleSafe runs ∧ (∀ r ∈ runs, r.line ∈ designatedLines) ∧
    (∀ r ∈ runs, r.sku ∈ skus7) ∧ StrictDedicatedSafe runs ∧
    (∀ r ∈ runs, r.line = "Line_B" →
      effectiveDirect runs r = [] ∧ effectiveSupplierCC runs r = []) :=
  checkFrozenAllergenSchedule_sound (evaluateFrozenAllergenSchedule_sound h)

/-! ## B1: 5-SKU chain on `Line_A`, zero washes -/

def b1Runs : List ProductionRun := @@runs_b1@@

theorem B1_chain_zero_wash :
    evaluateSchedule b1Runs = .verified ∧ changeoverWashCount b1Runs = 0 ∧
    evaluateFrozenAllergenSchedule b1Runs = .verified := by
  decide +kernel

/-! ## B2: 6-SKU antichain `K₂ = {SKU2 almond, SKU3 walnut}` -/

def K2 : List (List Allergen) := [skuDirect sku2, skuDirect sku3]

theorem K2_antichain : checkAntichain K2 = true := by decide +kernel

/-- Every safe single-line order of any runs producing `K₂` (in particular all `6! = 720`
    orders of SKU0..SKU5) needs at least one effective wash. -/
theorem B2_zero_wash_infeasible_all_orders :
    ∀ (ctx sched : List ProductionRun) (st : LineState),
      checkLineFrom ctx st sched = true → CoversAntichain ctx sched K2 →
      1 ≤ changeoverWashCount sched := by
  intro ctx sched st h hc
  exact antichain_wash_lower_bound ctx sched st K2 h (checkAntichain_sound K2_antichain) hc

def catalog6 : List ProductionRun := @@runs_catalog6@@

theorem B2_zero_wash_infeasible : evaluateScheduleWithAntichain 0 catalog6 K2 = .infeasible := by
  decide +kernel

def b2Opt : List ProductionRun := @@runs_b2opt@@

theorem B2_one_wash_optimal :
    evaluateScheduleWithAntichain 1 b2Opt K2 = .verified ∧ changeoverWashCount b2Opt = 1 ∧
    evaluateFrozenAllergenSchedule b2Opt = .verified := by
  decide +kernel

def b2NineBit : List ProductionRun := @@runs_b2ninebit@@

/-- Demonstrates that a nine-category allergen mask falsely accepts a zero-wash
    walnut-to-almond transition (`[SKU0, SKU1, SKU3, SKU2, SKU4, SKU5]`) that the species-aware
    model rejects because of unmitigated modeled walnut residue. This represents a potential
    allergen cross-contact hazard relevant to 21 CFR §117.135(c)(2)(i) and (c)(3). Actual
    allergen transfer, product adulteration, and statutory misbranding determinations remain
    outside the formal model (FDA Final Guidance Edition 5, D.11, distinguishes unintended
    cross-contact from ingredient declaration). -/
theorem B2_nineBit_false_zero_wash_separation :
    checkNineBitLineFrom [] b2NineBit = true ∧ changeoverWashCount b2NineBit = 0 ∧
    evaluateSchedule b2NineBit = .indeterminate ∧
    Allergen.treeNut .walnut ∈ skuDirect sku3 ∧ Allergen.treeNut .walnut ∉ skuDirect sku2 := by
  decide +kernel

/-! ## B3: 7-SKU antichain `K₃ = {SKU2, SKU3, SKU6}` -/

def K3 : List (List Allergen) := [skuDirect sku2, skuDirect sku3, skuDirect sku6]

theorem K3_antichain : checkAntichain K3 = true := by decide +kernel

/-- Every safe single-line order producing `K₃` (in particular all `7! = 5,040` orders of
    SKU0..SKU6) needs at least two effective washes. -/
theorem B3_one_wash_infeasible_all_orders :
    ∀ (ctx sched : List ProductionRun) (st : LineState),
      checkLineFrom ctx st sched = true → CoversAntichain ctx sched K3 →
      2 ≤ changeoverWashCount sched := by
  intro ctx sched st h hc
  exact antichain_wash_lower_bound ctx sched st K3 h (checkAntichain_sound K3_antichain) hc

def catalog7 : List ProductionRun := @@runs_catalog7@@

theorem B3_one_wash_infeasible : evaluateScheduleWithAntichain 1 catalog7 K3 = .infeasible := by
  decide +kernel

def b3Opt : List ProductionRun := @@runs_b3opt@@

theorem B3_two_wash_optimal :
    evaluateScheduleWithAntichain 2 b3Opt K3 = .verified ∧ changeoverWashCount b3Opt = 2 ∧
    evaluateFrozenAllergenSchedule b3Opt = .verified := by
  decide +kernel

/-! ## B4: two-hop rework recall trap -/

/-- Run 0 (SKU5, with sesame) is reworked into run 1 (SKU4, label adds soybean and sesame),
    which is reworked into run 2 (SKU2, label omits sesame). This historical witness violates
    two rules at once: rule (ii), undeclared sesame (and soybean) carried into run 2, and rule
    (iii), the sesame-free claims of SKU4 (run 1) and SKU2 (run 2) contradict the sesame they
    carry. `Phase9Gate3.b4IsolatedFail` / `b4IsolatedPass` isolate rule (ii). -/
def b4Runs : List ProductionRun := @@runs_b4@@

theorem B4_two_hop_reachable : ReworkReachable b4Runs 0 2 :=
  ReworkReachable.trans
    (ReworkReachable.edge (r := b4Runs[1]'(by decide)) (by decide +kernel) (by decide +kernel))
    (ReworkReachable.edge (r := b4Runs[2]'(by decide)) (by decide +kernel) (by decide +kernel))

theorem B4_sesame_carried :
    SubSet (directOf (b4Runs[0]'(by decide))) (effectiveDirect b4Runs (b4Runs[2]'(by decide))) :=
  (rework_transitive_sound (by decide +kernel) (by decide +kernel) (by decide +kernel)
    B4_two_hop_reachable).1

theorem B4_recall_trap :
    evaluateSchedule b4Runs = .indeterminate ∧
    Allergen.sesame ∈ effectiveDirect b4Runs (b4Runs[2]'(by decide)) ∧
    Allergen.sesame ∉ (b4Runs[2]'(by decide)).declaredLabel := by
  decide +kernel

/-! ## B5: adversarial rejections -/

def b5Cycle : List ProductionRun := @@runs_b5cycle@@

theorem B5_cycle_invalid : evaluateSchedule b5Cycle = .invalid := by decide +kernel

def b5Unknown : List ProductionRun := @@runs_b5unknown@@

theorem B5_unknown_invalid : evaluateSchedule b5Unknown = .invalid := by decide +kernel

/-- Walnut bar then almond bar with no wash; the almond run carries a "may contain walnut"
    statement, which does not satisfy cross-contact control. -/
def b5Pal : List ProductionRun := @@runs_b5pal@@

theorem B5_pal_indeterminate :
    evaluateSchedule b5Pal = .indeterminate ∧
    (b5Pal[1]'(by decide)).palDeclared = [.treeNut .walnut] := by
  decide +kernel

def b5Dry : List ProductionRun := @@runs_b5dry@@

theorem B5_dryBrush_indeterminate : evaluateSchedule b5Dry = .indeterminate := by decide +kernel

def b5Failed : List ProductionRun := @@runs_b5failed@@

theorem B5_failed_swab_indeterminate : evaluateSchedule b5Failed = .indeterminate := by
  decide +kernel

/-- Control: the same changeover with a passing swab is verified. -/
def b5Passed : List ProductionRun := @@runs_b5passed@@

theorem B5_passing_swab_verified : evaluateSchedule b5Passed = .verified := by decide +kernel

/-- Rework of the sesame trail bar into the almond bar clashes with its sesame-free claim, even
    with every reworked allergen on the label. -/
def b5Clash : List ProductionRun := @@runs_b5clash@@

theorem B5_rework_free_from_clash : evaluateSchedule b5Clash = .indeterminate := by
  decide +kernel

/-! ## B6: FDA Edition 5 coconut boundary -/

def b6Runs : List ProductionRun := @@runs_b6@@

theorem B6_coconut_not_major :
    evaluateSchedule b6Runs = .verified ∧ changeoverWashCount b6Runs = 0 ∧
    "shredded_coconut" ∈ sku0.nonMajorIngredients ∧ skuDirect sku0 = [] ∧
    evaluateFrozenAllergenSchedule b6Runs = .verified := by
  decide +kernel

/-! ## B7: dedicated line versus a line washed to below LOD -/

def b7Dedicated : List ProductionRun := @@runs_b7dedicated@@

theorem B7_dedicated_strict :
    checkStrictDedicatedSafe b7Dedicated = true ∧
    checkStrictDedicatedFree b7Dedicated (b7Dedicated[0]'(by decide)) = true ∧
    evaluateFrozenAllergenSchedule b7Dedicated = .verified := by
  decide +kernel

theorem B7_dedicated_sound : StrictDedicatedSafe b7Dedicated :=
  checkStrictDedicatedSafe_sound B7_dedicated_strict.1

/-- Milk bar, passing milk wet wash, then SKU0: passes the modeled schedule checks under the
    stated wash assumptions, but milk is in the below-LOD history, so the run is not strictly
    dedicated-free. -/
def b7Milk : List ProductionRun := @@runs_b7milk@@

theorem B7_washed_not_dedicated :
    checkScheduleSafe b7Milk = true ∧
    checkStrictDedicatedFree b7Milk (b7Milk[1]'(by decide)) = false ∧
    (runStateBefore b7Milk (b7Milk[1]'(by decide))).map
      (fun st => decide (Allergen.milk ∈ st.belowLODHistory)) = some true := by
  decide +kernel

/-- Walnut bar, passing wash, then SKU0: walnut washed below LOD still conflicts with SKU0's
    tree-nut-free claim (free-from claims are checked against below-LOD history). -/
def b7Walnut : List ProductionRun := @@runs_b7walnut@@

theorem B7_walnut_history_blocks_free_from : evaluateSchedule b7Walnut = .indeterminate := by
  decide +kernel

end RobustFormulation.Phase9Witnesses
'''


def canonical_provenance(csv_path: Path, skus) -> str:
    with Path(csv_path).open("r", encoding="utf-8", newline="") as handle:
        src = handle.read()
    canon = None
    if CANON_CSV.exists():
        with CANON_CSV.open("r", encoding="utf-8", newline="") as handle:
            canon = handle.read()
    if canon is not None and src == canon:
        return "data/allergen_skus.csv"
    if tuple(skus) == FROZEN_ALLERGEN_SKUS:
        return ("data/allergen_skus.csv contract (matches FROZEN_ALLERGEN_SKUS; source text "
                "differs from data/allergen_skus.csv)")
    return "CUSTOM CSV, differs from FROZEN_ALLERGEN_SKUS"



def _lean_doc_safe(text: str) -> str:
    """CSV text made safe inside a generated `/-- ... -/` doc comment (WR-06): `/-` and `-/`
    can no longer open or close a nested comment, `--` and backticks are neutralized, and
    control characters become `?`. Plain names (letters, digits, `_`) are unchanged. Only the
    doc prose changes; Lean string data (`lean_sku`) keeps the exact CSV text."""
    out = "".join(ch if ch.isprintable() else "?" for ch in str(text)).replace("`", "'")
    while "/-" in out or "-/" in out or "--" in out:
        out = out.replace("/-", "/ -").replace("-/", "- /").replace("--", "- -")
    return out


_P9_TIER3 = "/-! ## Tier 3: frozen catalog -/\n"
_P9_B1 = "/-! ## B1: 5-SKU chain on `Line_A`, zero washes -/\n"
_P9_SKUS7_DOC = "/-- The frozen 7-SKU catalog, in CSV order. -/\n"


def option_a_template_p9(template: str) -> str:
    """Option A for a CUSTOM CSV (WR-07, Bryan's Decision 2). `checkFrozenAllergenSchedule` and
    `evaluateFrozenAllergenSchedule` (and their soundness theorems) are bound to
    `canonicalSkus7`, an independent copy of `FROZEN_ALLERGEN_SKUS`, so they agree with the
    Python Tier 3 mirror (`.invalid` once a used SKU differs). `checkCustomAllergenSchedule` /
    `evaluateCustomAllergenSchedule` are bound to the caller catalog `skus7`, and the B1-B7
    benchmark theorems use the custom twin. Canonical CSVs never use this rewrite."""
    head, rest = template.split(_P9_TIER3)
    block, tail = rest.split(_P9_B1)
    if head.count(_P9_SKUS7_DOC) != 1:
        raise ValueError("Phase 9 template layout changed")
    head = head.replace(_P9_SKUS7_DOC, "/-- The caller's 7-SKU catalog from the CUSTOM CSV, in CSV "
                        "order (not the frozen catalog). -/\n")
    canon_block = re.sub(r"(?<![\w'])skus7(?![\w'])", "canonicalSkus7", block)
    custom_block = re.sub(r"(check|evaluate)FrozenAllergenSchedule", r"\1CustomAllergenSchedule",
                          block).replace("frozen catalog", "caller catalog (custom CSV)")
    tail = tail.replace("evaluateFrozenAllergenSchedule", "evaluateCustomAllergenSchedule")
    return (head + _P9_TIER3
            + "/-! Option A (WR-07): this module was emitted from a CUSTOM CSV. The `Frozen` checks\n"
              "below are bound to `canonicalSkus7`, an independent copy of the frozen catalog\n"
              "`FROZEN_ALLERGEN_SKUS`; the caller catalog `skus7` is used only by the `Custom`\n"
              "checks, which are NOT the frozen Tier 3 benchmark. -/\n\n"
              "/-- The frozen catalog (`FROZEN_ALLERGEN_SKUS`), independent of the caller CSV. -/\n"
              "def canonicalSkus7 : List AllergenSKU := [\n  @@canonical_skus7@@]\n\n"
            + canon_block
            + "/-! ## Custom catalog: the caller CSV (NOT the frozen Tier 3 benchmark) -/\n\n"
            + custom_block + _P9_B1 + tail)


def render_witnesses(csv_path=CANON_CSV) -> str:
    """Return the full Phase9Witnesses.lean text. Verifies every benchmark first."""
    skus = load_allergen_skus(csv_path)
    if len(skus) != 7 or tuple(s.sku_id for s in skus) != tuple(f"SKU{i}" for i in range(7)):
        raise ValueError("Phase 9 emission needs exactly SKU0..SKU6 in order")
    verify_benchmarks(skus)
    bm = benchmarks(skus)
    catalog = {s.sku_id: (f"sku{i}", s) for i, s in enumerate(skus)}
    unk = bm["b5unknown"][0].sku
    catalog[unk.sku_id] = ("skuUnknown", unk)
    sku_defs = "\n\n".join(
        f"/-- {_lean_doc_safe(s.sku_id)} `{_lean_doc_safe(s.name)}` (CSV row {i + 1}). -/\n"
        f"def sku{i} : AllergenSKU :=\n  {lean_sku(s)}"
        for i, s in enumerate(skus))
    tok = {
        "provenance": canonical_provenance(csv_path, skus),
        "sku_defs": sku_defs,
        "sku_unknown": lean_sku(unk),
        "skus7": "[" + ", ".join(f"sku{i}" for i in range(7)) + "]",
    }
    for key in ("b1", "catalog6", "catalog7", "b2opt", "b2ninebit", "b3opt", "b4", "b5cycle",
                "b5unknown", "b5pal", "b5dry", "b5failed", "b5passed", "b5clash", "b6",
                "b7dedicated", "b7milk", "b7walnut"):
        tok["runs_" + key] = lean_runs(bm[key], catalog)
    template = LEAN_TEMPLATE_P9
    if tuple(skus) != FROZEN_ALLERGEN_SKUS:
        template = option_a_template_p9(LEAN_TEMPLATE_P9)
        tok["canonical_skus7"] = ",\n  ".join(lean_sku(x) for x in FROZEN_ALLERGEN_SKUS)
    return fill_template(template, tok)


def fill_template(template: str, tok) -> str:
    """Single-pass substitution: the token set must equal the template's placeholders, and
    inserted text is never rescanned (a name such as ``lot_@@provenance@@`` stays literal)."""
    placeholders = set(re.findall(r"@@([a-z0-9_]+)@@", template))
    if placeholders != set(tok):
        raise ValueError(f"template/token mismatch: missing {sorted(placeholders - set(tok))}, "
                         f"unused {sorted(set(tok) - placeholders)}")
    return re.sub(r"@@([a-z0-9_]+)@@", lambda mm: tok[mm.group(1)], template)


def emit_phase9(out_path, csv_path=CANON_CSV) -> str:
    text = render_witnesses(csv_path)  # verification happens before the file is opened
    with Path(out_path).open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(text)
    return text


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--csv", default=str(CANON_CSV))
    ap.add_argument("--validate-csv", action="store_true")
    ap.add_argument("--emit-phase9", metavar="PATH")
    args = ap.parse_args(argv)
    if args.validate_csv:
        skus = load_allergen_skus(args.csv)
        print(f"OK: {len(skus)} SKUs in {args.csv}")
    if args.emit_phase9:
        emit_phase9(args.emit_phase9, args.csv)
        print(f"wrote {args.emit_phase9}")
    if not (args.validate_csv or args.emit_phase9):
        skus = load_allergen_skus(args.csv)
        info = verify_benchmarks(skus)
        print("all Phase 9 benchmarks hold:", dict(info))
    return 0


if __name__ == "__main__":
    sys.exit(main())
