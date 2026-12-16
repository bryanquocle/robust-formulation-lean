#!/usr/bin/env python3
"""
Phase 3 pipeline: validate COA ingredient CSVs (stdlib, exact Decimal), mirror the Lean
canonical robust LP (`buildRobustLP`) in exact Fraction arithmetic, solve the nominal and
box-robust LPs with HiGHS (scipy.optimize.linprog), rebuild exact epsilon = 0 rational
vertices and duals from the active basis, check them exactly, and emit
RobustFormulation/Witnesses.lean (Cases A-D + tampered-matrix test).

Floats from HiGHS only pick the basis. Every emitted number is an exact Fraction that this
script verifies, and Lean re-verifies every certificate in the kernel.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import math
import re
from dataclasses import dataclass, replace
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path
import sys
from types import MappingProxyType
import unicodedata

COMPONENTIAL_FIELDS = ("fat", "moisture", "protein", "salt")
VALID_ROLES = frozenset({"skeletal_meat", "poultry_meat", "water_ice", "binder_spi", "salt",
                         "seasoning"})
VALID_PROTEIN_GROUPS = frozenset({"group1", "group2", "none"})


def _seq(v, label: str = "sequence") -> tuple:
    """Materialize a sequence argument exactly once (WR-03 + WR-G03, as `_bio_seq` in Phase 8):
    lists, tuples, generators and single-use iterators all become the same tuple, so no entry
    point re-reads a consumed iterator. `None`, `str`, `bytes`, `bytearray`, mappings and
    non-iterables raise `ValueError`."""
    if v is None or isinstance(v, (str, bytes, bytearray, dict, MappingProxyType)):
        raise ValueError(f"{label} must be a sequence, not {type(v).__name__}")
    try:
        return tuple(v)
    except TypeError as exc:
        raise ValueError(f"{label} must be iterable, not {type(v).__name__}") from exc


def role_group_valid(role: str, pgroup: str, protein_free: bool) -> bool:
    """Mirror of Lean `roleGroupValid` (RT-01, 9 CFR 318.22(a)(2)-(3))."""
    if role in ("skeletal_meat", "poultry_meat"):
        return pgroup == "group1"
    if role == "binder_spi":
        return pgroup == "group2"
    if role in ("water_ice", "salt"):
        return pgroup == "none" and protein_free
    if role == "seasoning":
        return pgroup == "group2" or (pgroup == "none" and protein_free)
    return False


def parse_decimal(raw: str | None) -> Decimal:
    """Parse a CSV number exactly (RT-08). Floats are never used: `0.20000000000000001`
    stays distinct from `0.20`. Rejects blanks, junk, NaN and +/-Infinity."""
    if raw is None or not raw.strip():
        raise ValueError("missing value")
    try:
        value = Decimal(raw.strip())
    except InvalidOperation as exc:
        raise ValueError(f"not a number: {raw!r}") from exc
    if not value.is_finite():
        raise ValueError(f"non-finite value: {raw!r}")
    return value


REQUIRED_HEADERS = tuple(
    ["ingredient", "role", "protein_group"]
    + [f"{f}_{k}" for f in COMPONENTIAL_FIELDS for k in ("nom", "min", "max")]
    + ["cost_per_kg"]
)


def check_header(header: list[str] | None, csv_path: Path) -> None:
    """P3-03: reject a missing, blank, duplicated or incomplete header row before DictReader
    (DictReader silently keeps the last of two equal column names)."""
    if not header:
        raise ValueError(f"CSV has no header row: {csv_path}")
    names = [h.strip() for h in header]
    blanks = [i for i, h in enumerate(names) if not h]
    if blanks:
        raise ValueError(f"CSV header has blank column name(s) at position(s) {blanks}: {csv_path}")
    dups = sorted({h for h in names if names.count(h) > 1})
    if dups:
        raise ValueError(f"CSV header has duplicate column(s) {dups}: {csv_path}")
    missing = [h for h in REQUIRED_HEADERS if h not in names]
    if missing:
        raise ValueError(f"CSV header is missing required column(s) {missing}: {csv_path}")
    if names != header:
        raise ValueError(f"CSV header names carry surrounding whitespace: {csv_path}")


def validate_csv(csv_path: Path) -> list[dict[str, str]]:
    if not csv_path.exists():
        raise FileNotFoundError(f"Ingredient CSV not found: {csv_path}")

    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        header = next(csv.reader(handle), None)
        check_header(header, csv_path)
        handle.seek(0)
        reader = csv.DictReader(handle)
        rows = list(reader)

    if not rows:
        raise ValueError(f"Ingredient CSV is empty: {csv_path}")

    errors: list[str] = []
    seen: dict[str, int] = {}
    zero, one = Decimal(0), Decimal(1)
    for idx, row in enumerate(rows, start=2):
        name = (row.get("ingredient") or "").strip()
        if not name:
            errors.append(f"Row {idx}: missing ingredient name")
        elif name in seen:
            errors.append(f"Row {idx} ({name}): duplicate ingredient name (first on row {seen[name]})")
        else:
            seen[name] = idx
        role = (row.get("role") or "").strip()
        if role not in VALID_ROLES:
            errors.append(f"Row {idx} ({name}): invalid role={role!r}")
        pgroup = (row.get("protein_group") or "").strip()
        if pgroup not in VALID_PROTEIN_GROUPS:
            errors.append(f"Row {idx} ({name}): invalid protein_group={pgroup!r}")
        try:
            cost = parse_decimal(row.get("cost_per_kg"))
            if cost < zero:
                errors.append(f"Row {idx} ({name}): negative cost_per_kg={cost}")
        except ValueError as exc:
            errors.append(f"Row {idx} ({name}) cost_per_kg: {exc}")
        protein_free = False
        for field in COMPONENTIAL_FIELDS:
            try:
                lo = parse_decimal(row.get(f"{field}_min"))
                nom = parse_decimal(row.get(f"{field}_nom"))
                hi = parse_decimal(row.get(f"{field}_max"))
            except ValueError as exc:
                errors.append(f"Row {idx} ({name}) {field}: {exc}")
                continue
            if not (zero <= lo <= nom <= hi <= one):
                errors.append(
                    f"Row {idx} ({name}) {field}: invalid bounds "
                    f"[{lo}, {nom}, {hi}] (need 0 <= min <= nom <= max <= 1)"
                )
            if field == "protein":
                protein_free = lo == zero and hi == zero
        if role in VALID_ROLES and pgroup in VALID_PROTEIN_GROUPS and not role_group_valid(
            role, pgroup, protein_free
        ):
            errors.append(
                f"Row {idx} ({name}): role {role!r} inconsistent with protein_group {pgroup!r}"
                " (RT-01: meat/poultry -> group1, binder_spi -> group2, water_ice/salt -> none"
                " with zero protein, seasoning -> group2 or none with zero protein)"
            )

    if errors:
        raise ValueError("CSV validation failed:\n  " + "\n  ".join(errors))

    return rows


# ---------------------------------------------------------------------------
# Exact mirror of the Lean model (Types.lean, BoxRobust.lean, RobustLP.lean)
# ---------------------------------------------------------------------------

LEAN_ROLE = MappingProxyType({
    "skeletal_meat": "skeletalMeat",
    "poultry_meat": "poultryMeat",
    "water_ice": "waterIce",
    "binder_spi": "binderSPI",
    "salt": "salt",
    "seasoning": "seasoning",
})


@dataclass(frozen=True)
class Ingredient:
    """Mirror of Lean `IngredientBox` (exact Fractions) plus the CSV nominal composition."""

    name: str
    role: str  # CSV role spelling
    group: str  # group1 | group2 | none
    fat: tuple[Fraction, Fraction]
    moisture: tuple[Fraction, Fraction]
    protein: tuple[Fraction, Fraction]
    salt: tuple[Fraction, Fraction]
    cost: Fraction
    nominal: tuple[Fraction, Fraction, Fraction, Fraction]  # fat, moisture, protein, salt


@dataclass(frozen=True)
class Limits:
    """Mirror of Lean `FSISLimits`."""

    y_lo: Fraction
    y_hi: Fraction
    max_fat: Fraction
    max_fat_plus_aw: Fraction
    min_protein: Fraction
    min_salt: Fraction
    max_salt: Fraction
    seasoning_target: Fraction
    max_spi: Fraction
    group2_allowance: Fraction
    min_skeletal_meat: Fraction
    max_poultry_excl_water: Fraction


DEFAULT_LIMITS = Limits(
    y_lo=Fraction(22, 25), y_hi=Fraction(23, 25), max_fat=Fraction(3, 10),
    max_fat_plus_aw=Fraction(2, 5), min_protein=Fraction(3, 25), min_salt=Fraction(9, 500),
    max_salt=Fraction(11, 500), seasoning_target=Fraction(3, 200), max_spi=Fraction(1, 50),
    group2_allowance=Fraction(1, 100), min_skeletal_meat=Fraction(13, 20),
    max_poultry_excl_water=Fraction(3, 20),
)


def load_ingredients(csv_path: Path) -> list[Ingredient]:
    rows = validate_csv(csv_path)
    out = []
    for row in rows:
        def iv(field: str) -> tuple[Fraction, Fraction]:
            return (Fraction(parse_decimal(row[f"{field}_min"])), Fraction(parse_decimal(row[f"{field}_max"])))

        out.append(
            Ingredient(
                name=row["ingredient"].strip(), role=row["role"].strip(),
                group=row["protein_group"].strip(), fat=iv("fat"), moisture=iv("moisture"),
                protein=iv("protein"), salt=iv("salt"),
                cost=Fraction(parse_decimal(row["cost_per_kg"])),
                nominal=tuple(Fraction(parse_decimal(row[f"{f}_nom"])) for f in COMPONENTIAL_FIELDS),
            )
        )
    return out


def worst_upper(coeff: Fraction, iv: tuple[Fraction, Fraction]) -> Fraction:
    """Lean `worstCaseUpperCoeff`."""
    return coeff * iv[1] if coeff >= 0 else coeff * iv[0]


def worst_lower(coeff: Fraction, iv: tuple[Fraction, Fraction]) -> Fraction:
    """Lean `worstCaseLowerCoeff`."""
    return coeff * iv[0] if coeff >= 0 else coeff * iv[1]


def kappa(name: str, ing: Ingredient) -> tuple[int, int, int, int]:
    """Lean coefficient families `fatK`, `moistureK`, ... (f, w, p, s)."""
    g2 = ing.group == "group2"
    return {
        "fat": (1, 0, 0, 0),
        "moisture": (0, 1, 0, 0),
        "protein": (0, 0, 1, 0),
        "salt": (0, 0, 0, 1),
        "group2Protein": (0, 0, 1 if g2 else 0, 0),
        "branch1": (1, 1, -4, 0),
        "branch2": (1, 1, 0 if g2 else -4, 0),
    }[name]


def upper(name: str, ing: Ingredient) -> Fraction:
    k = kappa(name, ing)
    ivs = (ing.fat, ing.moisture, ing.protein, ing.salt)
    return sum((worst_upper(Fraction(c), iv) for c, iv in zip(k, ivs)), Fraction(0))


def lower(name: str, ing: Ingredient) -> Fraction:
    k = kappa(name, ing)
    ivs = (ing.fat, ing.moisture, ing.protein, ing.salt)
    return sum((worst_lower(Fraction(c), iv) for c, iv in zip(k, ivs)), Fraction(0))


def sub_one_upper(name: str, ing: Ingredient) -> Fraction:
    """Lean `(LinCoeff.subOne k).upper ing`: the box upper bound of `k - 1`."""
    k = kappa(name, ing)
    ivs = (ing.fat, ing.moisture, ing.protein, ing.salt)
    return sum((worst_upper(Fraction(c) - 1, iv) for c, iv in zip(k, ivs)), Fraction(0))


def coupled_upper(name: str, ing: Ingredient) -> Fraction:
    """Lean `LinCoeff.coupledUpper` (Phase 4): exact upper bound of `k` over the COA box cut by
    mass closure `f + w + p + s <= 1`, `min(upper k, 1 + upper (k - 1))`."""
    return min(upper(name, ing), 1 + sub_one_upper(name, ing))


def coupled_line_valid(ing: Ingredient) -> bool:
    """Lean `checkCoupledLineValid` non-emptiness guard: the lower corner is mass-closed."""
    return ing.fat[0] + ing.moisture[0] + ing.protein[0] + ing.salt[0] <= 1


def check_coupled_inputs(ings: list[Ingredient]) -> None:
    bad = [i.name for i in ings if not coupled_line_valid(i)]
    if bad:
        raise ValueError(f"coupled box empty (fat_min + moisture_min + protein_min + salt_min > 1): {bad}")


def role_ind(role: str, ing: Ingredient) -> Fraction:
    return Fraction(1) if ing.role == role else Fraction(0)


ROBUST_M = 22


def robust_rows(lim: Limits, ings: list[Ingredient], up=None) -> list[tuple[list[Fraction], Fraction]]:
    """Exact mirror of Lean `robustRow` (row i: rhs <= sum_j coeff_j * x_j). With
    `up=coupled_upper` it mirrors Lean `coupledRow` (Phase 4, rows 8-13 and 18-19)."""
    up = upper if up is None else up
    lo, hi = lim.y_lo, lim.y_hi
    L, g = lim.max_fat_plus_aw, lim.group2_allowance
    P = lim.max_poultry_excl_water

    def row(f, rhs):
        return ([Fraction(f(ing)) for ing in ings], Fraction(rhs))

    rows = [
        row(lambda i: 1, 1),
        row(lambda i: -1, -1),
        row(lambda i: role_ind("skeletal_meat", i), lim.min_skeletal_meat),
        row(lambda i: -role_ind("poultry_meat", i) + -P * role_ind("water_ice", i), -P),
        row(lambda i: role_ind("seasoning", i), lim.seasoning_target),
        row(lambda i: -role_ind("seasoning", i), -lim.seasoning_target),
    ]
    for y in (lo, hi):
        rows.append(row(lambda i: -role_ind("binder_spi", i), -(lim.max_spi * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: -up("fat", i), -(lim.max_fat * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: -up("branch1", i), -(1 + (L - 1) * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: -up("branch2", i), -(1 + (L - 1 + 4 * g) * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: lower("protein", i), lim.min_protein * y))
    for y in (lo, hi):
        rows.append(row(lambda i: lower("salt", i), lim.min_salt * y))
    for y in (lo, hi):
        rows.append(row(lambda i: -up("salt", i), -(lim.max_salt * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: lower("moisture", i), 1 - y))
    assert len(rows) == ROBUST_M
    return rows


def _lp_rat(v, label: str = "value") -> Fraction:
    """Strict exact-rational coercion for the LP mirror (WR-02). Accepts `Fraction`, non-`bool`
    `int`, and finite `Decimal` (converted exactly). Rejects `bool`, `float`, non-finite
    `Decimal` and everything else with `ValueError`, so no IEEE-754 rounding ever enters exact
    certificate checking."""
    if isinstance(v, bool):
        raise ValueError(f"{label}: bool is not an exact rational")
    if isinstance(v, Fraction):
        return v
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, Decimal):
        if not v.is_finite():
            raise ValueError(f"{label}: non-finite Decimal {v!r}")
        return Fraction(v)
    raise ValueError(f"{label}: expected Fraction, int or finite Decimal, got {type(v).__name__}")


def _lp_vec(v, label: str = "vector") -> tuple:
    """Materialize a vector once into an immutable tuple of exact rationals."""
    if v is None or isinstance(v, (str, bytes, bytearray, dict, MappingProxyType)):
        raise ValueError(f"{label}: expected a sequence of exact rationals")
    try:
        items = tuple(v)
    except TypeError:
        raise ValueError(f"{label}: expected a sequence of exact rationals") from None
    return tuple(_lp_rat(a, f"{label}[{i}]") for i, a in enumerate(items))


def _lp_shape(A, b, c) -> tuple:
    """Exact `m x n` rectangular shape (WR-02): `len(A) == len(b)` and every row of `A` has
    `len(c)` entries. Returns the coerced `(A, b, c)`."""
    b, c = _lp_vec(b, "b"), _lp_vec(c, "c")
    if A is None or isinstance(A, (str, bytes, bytearray, dict, MappingProxyType)):
        raise ValueError("A: expected a sequence of rows")
    try:
        rows = tuple(A)
    except TypeError:
        raise ValueError("A: expected a sequence of rows") from None
    A = tuple(_lp_vec(r, f"A[{i}]") for i, r in enumerate(rows))
    if len(A) != len(b):
        raise ValueError(f"LP shape: A has {len(A)} rows but b has {len(b)} entries")
    for i, r in enumerate(A):
        if len(r) != len(c):
            raise ValueError(f"LP shape: row {i} of A has {len(r)} entries, c has {len(c)}")
    return A, b, c


@dataclass(frozen=True)
class LP:
    """min c.x  s.t.  A x >= b,  x >= 0 (Lean `LPData`). Entries are stored as immutable
    tuples of exact rationals with an exact `m x n` shape (WR-02)."""

    A: tuple
    b: tuple
    c: tuple

    def __post_init__(self):
        A, b, c = _lp_shape(self.A, self.b, self.c)
        object.__setattr__(self, "A", A)
        object.__setattr__(self, "b", b)
        object.__setattr__(self, "c", c)


def _check_lp(lp) -> LP:
    """Re-validate an `LP` at a checker boundary, including records built with
    `object.__new__(LP)` whose fields are unset or were never coerced."""
    if not isinstance(lp, LP):
        raise ValueError("expected an LP record")
    try:
        A, b, c = lp.A, lp.b, lp.c
    except AttributeError:
        raise ValueError("LP record has unset fields") from None
    _lp_shape(A, b, c)
    return lp


def build_robust_lp(lim: Limits, ings: list[Ingredient]) -> LP:
    rows = robust_rows(lim, ings)
    return LP([r[0] for r in rows], [r[1] for r in rows], [i.cost for i in ings])


def build_coupled_robust_lp(lim: Limits, ings: list[Ingredient]) -> LP:
    """Exact mirror of Lean `buildCoupledRobustLP` (Phase 4)."""
    rows = robust_rows(lim, ings, up=coupled_upper)
    return LP([r[0] for r in rows], [r[1] for r in rows], [i.cost for i in ings])


def nominal_ingredient(ing: Ingredient) -> Ingredient:
    f, w, p, s = ing.nominal
    return replace(ing, fat=(f, f), moisture=(w, w), protein=(p, p), salt=(s, s))


def build_nominal_lp(lim: Limits, ings: list[Ingredient], y_nom: Fraction) -> LP:
    return build_robust_lp(replace(lim, y_lo=y_nom, y_hi=y_nom), [nominal_ingredient(i) for i in ings])


def build_coupled_nominal_lp(lim: Limits, ings: list[Ingredient], y_nom: Fraction) -> LP:
    return build_coupled_robust_lp(replace(lim, y_lo=y_nom, y_hi=y_nom),
                                   [nominal_ingredient(i) for i in ings])


def dot(u, v) -> Fraction:
    """Exact dot product of two equal-length exact-rational vectors (WR-02)."""
    u, v = _lp_vec(u, "u"), _lp_vec(v, "v")
    if len(u) != len(v):
        raise ValueError(f"dot: length mismatch {len(u)} vs {len(v)}")
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_vec(A, x):
    """`A x` for a rectangular matrix whose rows all have `len(x)` entries."""
    x = _lp_vec(x, "x")
    return [dot(row, x) for row in A]


def vec_mat(y, A, n):
    """`yᵀ A` for `len(y) == len(A)` rows of exactly `n` entries each."""
    y = _lp_vec(y, "y")
    rows = tuple(_lp_vec(r, f"A[{i}]") for i, r in enumerate(A))
    if len(y) != len(rows):
        raise ValueError(f"vec_mat: y has {len(y)} entries, A has {len(rows)} rows")
    if any(len(r) != n for r in rows):
        raise ValueError(f"vec_mat: every row of A must have {n} entries")
    return [sum((y[i] * rows[i][j] for i in range(len(rows))), Fraction(0)) for j in range(n)]


# ---------------------------------------------------------------------------
# Exact linear algebra and exact certificate reconstruction
# ---------------------------------------------------------------------------


def solve_square(M: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact Gauss-Jordan solve of a nonsingular square system."""
    n = len(M)
    aug = [list(map(Fraction, M[i])) + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular basis matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [a - fac * b for a, b in zip(aug[r], aug[col])]
    return [aug[i][n] for i in range(n)]


def rank(rows: list[list[Fraction]]) -> int:
    m = [list(r) for r in rows]
    rk, ncol = 0, len(m[0]) if m else 0
    for col in range(ncol):
        piv = next((r for r in range(rk, len(m)) if m[r][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for r in range(len(m)):
            if r != rk and m[r][col] != 0:
                fac = m[r][col] / m[rk][col]
                m[r] = [a - fac * b for a, b in zip(m[r], m[rk])]
        rk += 1
    return rk


@dataclass(frozen=True)
class Certificate:
    """Primal point, dual point and objective, stored as exact rationals (WR-02)."""

    x: tuple
    y: tuple
    obj: Fraction

    def __post_init__(self):
        object.__setattr__(self, "x", _lp_vec(self.x, "x"))
        object.__setattr__(self, "y", _lp_vec(self.y, "y"))
        object.__setattr__(self, "obj", _lp_rat(self.obj, "obj"))


def _check_cert(cert) -> Certificate:
    if not isinstance(cert, Certificate):
        raise ValueError("expected a Certificate record")
    try:
        x, y, obj = cert.x, cert.y, cert.obj
    except AttributeError:
        raise ValueError("Certificate record has unset fields") from None
    _lp_vec(x, "x")
    _lp_vec(y, "y")
    _lp_rat(obj, "obj")
    return cert


def check_primal_dual(lp: LP, cert: Certificate) -> bool:
    """Exact mirror of Lean `checkPrimalDual` with epsilon = 0. Malformed records or entries
    raise `ValueError`; a well-typed certificate of the wrong length returns `False`."""
    _check_lp(lp)
    _check_cert(cert)
    n, m = len(lp.c), len(lp.b)
    return (
        len(cert.x) == n and len(cert.y) == m
        and all(v >= 0 for v in cert.x) and all(v >= 0 for v in cert.y)
        and all(lhs >= rhs for lhs, rhs in zip(mat_vec(lp.A, cert.x), lp.b))
        and all(v <= cj for v, cj in zip(vec_mat(cert.y, lp.A, n), lp.c))
        and cert.obj == dot(lp.c, cert.x) and dot(lp.b, cert.y) == cert.obj
    )


def highs(lp: LP):
    """Solve with HiGHS. Returns the scipy result (floats used only to pick the basis)."""
    import numpy as np
    from scipy.optimize import linprog

    A_ub = -np.array([[float(v) for v in row] for row in lp.A])
    b_ub = -np.array([float(v) for v in lp.b])
    c = np.array([float(v) for v in lp.c])
    return linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * len(c), method="highs")


def canonical_duals(lp: LP, y: list[Fraction]) -> list[Fraction]:
    """Move dual weight on identical rows `(A[i], b[i])` onto the lowest index, so the emitted
    dual does not depend on which duplicate the solver happened to pick."""
    y = list(y)
    for i in range(len(y)):
        if y[i] != 0:
            r = next(k for k in range(i + 1) if lp.A[k] == lp.A[i] and lp.b[k] == lp.b[i])
            if r != i:
                y[r] += y[i]
                y[i] = Fraction(0)
    return y


def _pick_rows(A, ordered_rows: list[int], cols: list[int]) -> list[int] | None:
    chosen: list[int] = []
    for i in ordered_rows:
        if len(chosen) == len(cols):
            break
        cand = chosen + [i]
        if rank([[A[r][j] for j in cols] for r in cand]) == len(cand):
            chosen = cand
    return chosen if len(chosen) == len(cols) else None


def _cert_from_basis(lp: LP, rows: list[int], cols: list[int]) -> Certificate:
    n, m = len(lp.c), len(lp.b)
    x = [Fraction(0)] * n
    y = [Fraction(0)] * m
    if cols:
        xb = solve_square([[lp.A[r][j] for j in cols] for r in rows], [lp.b[r] for r in rows])
        yr = solve_square([[lp.A[r][j] for r in rows] for j in cols], [lp.c[j] for j in cols])
        for j, v in zip(cols, xb):
            x[j] = v
        for r, v in zip(rows, yr):
            y[r] = v
    y = canonical_duals(lp, y)
    return Certificate(x, y, dot(lp.c, x))


def exact_vertex(lp: LP, res, tol: float = 1e-7) -> Certificate:
    """Rebuild an exact optimal vertex and dual from HiGHS's solution, then verify exactly.

    Basis columns are the positive x_j plus, when the vertex is primal degenerate (P3-07),
    zero-valued columns whose reduced cost is ~0. Rows are active constraints, preferring
    large duals, then the lowest index. Only a certificate passing `check_primal_dual` is
    returned; floats never reach the output."""
    n, m = len(lp.c), len(lp.b)
    xf = list(res.x)
    duals = [max(0.0, -float(v)) for v in res.ineqlin.marginals]  # y = -marginals >= 0
    slack = [sum(float(lp.A[i][j]) * xf[j] for j in range(n)) - float(lp.b[i]) for i in range(m)]
    rc = [float(lp.c[j]) - sum(duals[i] * float(lp.A[i][j]) for i in range(m)) for j in range(n)]
    positive = [j for j in range(n) if xf[j] > tol]
    zero_tight = sorted((j for j in range(n) if xf[j] <= tol and abs(rc[j]) <= tol),
                        key=lambda j: (abs(rc[j]), j))
    active = sorted((i for i in range(m) if abs(slack[i]) <= tol), key=lambda i: (-duals[i], i))
    for extra in range(len(zero_tight) + 1):
        for combo in itertools.combinations(zero_tight, extra):
            cols = positive + list(combo)
            rows = _pick_rows(lp.A, active, cols)
            if rows is None:
                continue
            try:
                cert = _cert_from_basis(lp, rows, cols)
            except ValueError:
                continue
            if check_primal_dual(lp, cert):
                return cert
    raise ValueError("exact certificate reconstruction failed verification")


def exact_simplex_max(T: list[list[Fraction]], rhs: list[Fraction], obj: list[Fraction],
                      basis: list[int]) -> list[Fraction]:
    """Exact tableau simplex (Bland's rule) for max obj.z s.t. T z = rhs, z >= 0, starting from
    a feasible basis whose columns are unit vectors. Returns the optimal vertex."""
    T = [list(map(Fraction, row)) for row in T]
    rhs = list(map(Fraction, rhs))
    nv = len(obj)
    basis = list(basis)
    while True:
        red = [obj[j] - sum((obj[basis[i]] * T[i][j] for i in range(len(T))), Fraction(0))
               for j in range(nv)]
        enter = next((j for j in range(nv) if red[j] > 0), None)
        if enter is None:
            break
        best = None
        for i in range(len(T)):
            if T[i][enter] > 0:
                ratio = rhs[i] / T[i][enter]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        if best is None:
            raise ValueError("unbounded auxiliary LP")
        r = best[1]
        pv = T[r][enter]
        T[r] = [v / pv for v in T[r]]
        rhs[r] = rhs[r] / pv
        for i in range(len(T)):
            if i != r and T[i][enter] != 0:
                fac = T[i][enter]
                T[i] = [a - fac * b for a, b in zip(T[i], T[r])]
                rhs[i] -= fac * rhs[r]
        basis[r] = enter
    z = [Fraction(0)] * nv
    for i, j in enumerate(basis):
        z[j] = rhs[i]
    return z


def primitive(y: list[Fraction]) -> list[Fraction]:
    """Scale a nonzero rational vector to its primitive integer multiple (positive scale)."""
    den = 1
    for v in y:
        den = den * v.denominator // math.gcd(den, v.denominator)
    ints = [int(v * den) for v in y]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    return [Fraction(v // g) for v in ints] if g else list(y)


def farkas_ray(lp: LP) -> list[Fraction]:
    """Exact inequality-form Farkas ray: y >= 0, y^T A <= 0, y^T b > 0 (Lean `checkFarkasIneq`).

    Solves  max b.y  s.t.  A^T y + t = 0,  1.y + u = 1,  y, t, u >= 0  with an exact simplex
    (no float tolerances, P3-08), then scales the ray to a primitive integer vector."""
    n, m = len(lp.c), len(lp.b)
    nv = m + n + 1
    T = []
    for k in range(n):
        row = [lp.A[i][k] for i in range(m)] + [Fraction(0)] * (n + 1)
        row[m + k] = Fraction(1)
        T.append(row)
    T.append([Fraction(1)] * m + [Fraction(0)] * n + [Fraction(1)])
    rhs = [Fraction(0)] * n + [Fraction(1)]
    obj = list(lp.b) + [Fraction(0)] * (n + 1)
    z = exact_simplex_max(T, rhs, obj, list(range(m, nv)))
    y = z[:m]
    if dot(lp.b, y) <= 0:
        raise ValueError("failed to extract Farkas ray (LP may be feasible or near-degenerate)")
    y = primitive(y)
    if not check_farkas_ineq(lp, y):
        raise ValueError("failed to extract Farkas ray (LP may be feasible or near-degenerate)")
    return y


def check_farkas_ineq(lp: LP, y: list[Fraction]) -> bool:
    """Exact mirror of Lean `checkFarkasIneq`. Malformed records or entries raise
    `ValueError`; a well-typed ray of the wrong length returns `False`."""
    _check_lp(lp)
    y = _lp_vec(y, "y")
    n = len(lp.c)
    return (
        len(y) == len(lp.b) and all(v >= 0 for v in y)
        and all(v <= 0 for v in vec_mat(y, lp.A, n)) and dot(lp.b, y) > 0
    )


# ---------------------------------------------------------------------------
# Finished-product compliance mirror (Lean `Compliant`), for Case B
# ---------------------------------------------------------------------------


def compliance_conjuncts(lim: Limits, ings, x, comps, Y: Fraction) -> list[bool]:
    """Lean `Compliant` conjuncts in order (index 0..11). `comps` = (fat, moisture, protein, salt)."""
    F = sum((xi * c[0] for xi, c in zip(x, comps)), Fraction(0))
    W = sum((xi * c[1] for xi, c in zip(x, comps)), Fraction(0))
    P = sum((xi * c[2] for xi, c in zip(x, comps)), Fraction(0))
    P2 = sum((xi * c[2] for xi, c, i in zip(x, comps, ings) if i.group == "group2"), Fraction(0))
    S = sum((xi * c[3] for xi, c in zip(x, comps)), Fraction(0))

    def role(r):
        return sum((xi for xi, i in zip(x, ings) if i.role == r), Fraction(0))

    p2fin = P2 / Y
    excess = Fraction(0) if p2fin <= lim.group2_allowance else p2fin - lim.group2_allowance
    aw = (W - (1 - Y)) / Y - 4 * (P / Y - excess)
    return [
        all(xi >= 0 for xi in x), sum(x) == 1, lim.min_skeletal_meat <= role("skeletal_meat"),
        role("poultry_meat") <= lim.max_poultry_excl_water * (1 - role("water_ice")),
        role("seasoning") == lim.seasoning_target, role("binder_spi") / Y <= lim.max_spi,
        F / Y <= lim.max_fat, F / Y + aw <= lim.max_fat_plus_aw, lim.min_protein <= P / Y,
        lim.min_salt <= S / Y, S / Y <= lim.max_salt, 1 - Y <= W,
    ]


def mass_closed(c) -> bool:
    return c[0] + c[1] + c[2] + c[3] <= 1


def adversarial_lot(lim: Limits, ings, x):
    """Search COA box corners (moisture lowered only as needed for mass closure,
    f + w + p + s <= 1 per ingredient, P3-06) at both yield ends for a lot breaking 319.180(a)
    fat (conjunct 6) or fat + added water (conjunct 7, 318.22(b))."""
    corners = []
    for p_g2 in (0, 1):  # group-2 protein at lo / hi
        comps = []
        for i in ings:
            f = i.fat[1]
            p = i.protein[1] if (i.group == "group2" and p_g2) else i.protein[0]
            s_ = i.salt[0]
            w = min(i.moisture[1], 1 - f - p - s_)
            if w < i.moisture[0]:
                comps = None
                break
            comps.append((f, w, p, s_))
        if comps is not None:
            corners.append(comps)
    for target in (6, 7):
        for comps in corners:
            for Y in (lim.y_lo, lim.y_hi):
                conj = compliance_conjuncts(lim, ings, x, comps, Y)
                if not conj[target]:
                    assert all(mass_closed(c) for c in comps)
                    return comps, Y, target
    raise ValueError("no mass-closed adversarial corner violates fat or fat + added water")


def first_failure(conj: list[bool]) -> int:
    """Prefer the 319.180(a) fat (6) and fat + added water (7) conjuncts."""
    for k in (6, 7):
        if not conj[k]:
            return k
    raise ValueError("isolated case does not fail fat or fat + added water")


# ---------------------------------------------------------------------------
# Lean emitter
# ---------------------------------------------------------------------------


def q(v: Fraction) -> str:
    v = Fraction(v)
    return f"({v.numerator})" if v.denominator == 1 else f"({v.numerator}/{v.denominator})"


def qlist(vs) -> str:
    return "[" + ", ".join(q(v) for v in vs) + "]"


def lean_ing(i: Ingredient) -> str:
    def iv(t):
        return f"⟨{q(t[0])}, {q(t[1])}⟩"

    return (f'⟨"{i.name}", .{LEAN_ROLE[i.role]}, .{i.group}, {iv(i.fat)}, {iv(i.moisture)}, '
            f"{iv(i.protein)}, {iv(i.salt)}, {q(i.cost)}⟩")


def lean_comp(c) -> str:
    return "⟨" + ", ".join(q(v) for v in c) + "⟩"


def lean_cert(c: Certificate) -> str:
    return f"⟨{qlist(c.x)}, {qlist(c.y)}, {q(c.obj)}, {q(c.obj)}, 0⟩"


#: Case C declared input: meat protein COA lower bounds (independent box, P3-02/P3-04).
CASE_C_PROTEIN_MIN = MappingProxyType({"beef_80_20": Fraction(8, 100), "pork_50_50": Fraction(5, 100)})

#: Case D declared recipe: beef, pork, water, SPI, salt, seasoning (meatless slurry, P3-04).
CASE_D_RECIPE = (Fraction(0), Fraction(0), Fraction(768, 1000), Fraction(20, 100),
                 Fraction(17, 1000), Fraction(15, 1000))


def widen(ings: list[Ingredient]) -> list[Ingredient]:
    """Case C: protein COA lower bounds replaced by CASE_C_PROTEIN_MIN (mirrors Lean
    `widenProteinMin`)."""
    return [replace(i, protein=(CASE_C_PROTEIN_MIN[i.name], i.protein[1]))
            if i.name in CASE_C_PROTEIN_MIN else i for i in ings]


def render_phase1(csv_path: Path) -> tuple:
    lim = DEFAULT_LIMITS
    ings = load_ingredients(csv_path)
    n = len(ings)
    y_nom = (lim.y_lo + lim.y_hi) / 2

    # Case A: robust and nominal optima, exact epsilon = 0
    robust_lp = build_robust_lp(lim, ings)
    res_r = highs(robust_lp)
    if res_r.status != 0:
        raise ValueError(f"robust LP not solved: {res_r.message}")
    robust = exact_vertex(robust_lp, res_r)
    nominal_lp = build_nominal_lp(lim, ings, y_nom)
    res_n = highs(nominal_lp)
    if res_n.status != 0:
        raise ValueError(f"nominal LP not solved: {res_n.message}")
    nominal = exact_vertex(nominal_lp, res_n)
    por = robust.obj - nominal.obj

    # Case B: the nominal optimum over the real COA boxes, with an explicit adversarial lot
    nominal_feasible_robust = all(
        lhs >= rhs for lhs, rhs in zip(mat_vec(robust_lp.A, nominal.x), robust_lp.b))
    if nominal_feasible_robust:
        raise ValueError("Case B needs the nominal optimum to fail the robust LP")
    lot, y_adv, conj = adversarial_lot(lim, ings, nominal.x)
    noms = [i.nominal for i in ings]
    yield_only = first_failure(compliance_conjuncts(lim, ings, nominal.x, noms, y_adv))
    coa_only = first_failure(compliance_conjuncts(lim, ings, nominal.x, lot, y_nom))

    # Case C: widened COA variance -> exact Farkas ray on the canonical LP
    wide = widen(ings)
    wide_lp = build_robust_lp(lim, wide)
    if highs(wide_lp).status != 2:
        raise ValueError("Case C widened LP is not infeasible")
    ray = farkas_ray(wide_lp)

    # Tampered matrix (RT-07): one coefficient of a binding fat row, pork made to look leaner
    pork = next(j for j, i in enumerate(ings) if i.name == "pork_50_50")
    t_row = 8
    if robust_lp.b[t_row] != dot(robust_lp.A[t_row], robust.x):
        raise ValueError("tamper row is not binding at the robust optimum")
    t_val = robust_lp.A[t_row][pork] + Fraction(1, 10)
    tA = [list(r) for r in robust_lp.A]
    tA[t_row][pork] = t_val
    tampered_lp = LP(tA, robust_lp.b, robust_lp.c)
    tampered = exact_vertex(tampered_lp, highs(tampered_lp))
    if check_primal_dual(robust_lp, tampered):
        raise ValueError("tampered certificate unexpectedly checks on the canonical LP")

    caseD = list(CASE_D_RECIPE)
    names = [i.name for i in ings]
    if names != ["beef_80_20", "pork_50_50", "water_ice", "soy_protein_isolate", "salt", "seasoning_cure"]:
        raise ValueError(f"unexpected CSV ingredient order: {names}")

    labels = {6: "finished fat <= 30% (9 CFR 319.180(a))",
              7: "fat + added water <= 40% (9 CFR 319.180(a), 318.22(b))"}

    def path(k: int) -> str:
        return ".2" * k + ".1"
    text = LEAN_TEMPLATE.format(
        provenance=csv_provenance(csv_path, "sausage_ingredients.csv"),
        ings=",\n  ".join(lean_ing(i) for i in ings),
        noms=", ".join(lean_comp(i.nominal) for i in ings),
        ynom=q(y_nom), robust=lean_cert(robust), nominal=lean_cert(nominal), por=q(por),
        por_float=f"{float(por):.6f}", robust_float=f"{float(robust.obj):.6f}",
        nominal_float=f"{float(nominal.obj):.6f}",
        lot=", ".join(lean_comp(c) for c in lot), yadv=q(y_adv), conj_path=path(conj),
        conj_label=labels[conj], yo_path=path(yield_only), yo_label=labels[yield_only],
        co_path=path(coa_only), co_label=labels[coa_only],
        wide=",\n  ".join(lean_ing(i) for i in wide), ray=qlist(ray),
        beef_pmin=q(CASE_C_PROTEIN_MIN["beef_80_20"]), pork_pmin=q(CASE_C_PROTEIN_MIN["pork_50_50"]),
        caseD=qlist(caseD), caseD_recipe=qlist(CASE_D_RECIPE), t_row=t_row, t_col=pork, t_val=q(t_val), tampered=lean_cert(tampered),
        m=ROBUST_M, n=n,
    )
    return text, {"robust_obj": robust.obj, "nominal_obj": nominal.obj, "por": por,
            "violated_conjunct": conj, "yield_only_conjunct": yield_only,
            "coa_only_conjunct": coa_only, "adv_lot": lot, "adv_y": y_adv, "robust_x": robust.x, "nominal_x": nominal.x,
            "ray": ray, "tampered_x": tampered.x}


LEAN_TEMPLATE = '''-- GENERATED by python/solve_and_emit.py from {provenance}. Do not edit by hand.
-- Scope: results hold for the mathematical model in SPEC.md (independent COA boxes, moisture-only
-- cook shrink, the listed limits) and exclude the SPEC.md §5 items (cure/phosphate limits, the
-- 318.22(b) laboratory determination, labeling, lethality). HiGHS only chooses a basis; the exact
-- rational certificates below are rebuilt from it in Python and every claim is re-checked by the
-- Lean kernel (`decide +kernel`). Lots are inside their COA boxes (`checkRealizes`).
-- Units: costs are USD per kg of RAW batch (before cook shrink).
import RobustFormulation.RobustLP

namespace RobustFormulation.Witnesses
open RobustFormulation

set_option maxHeartbeats 16000000

def L : FSISLimits := defaultFSISLimits

/-- Ingredient boxes from the COA CSV (order: beef, pork, water, SPI, salt, seasoning). -/
def ings : List IngredientBox := [
  {ings}]

/-- Nominal COA compositions (CSV `_nom` columns) and nominal cook yield. -/
def noms : List Comp := [{noms}]
def yNom : Rat := {ynom}

/-! ## Case A: robust optimum, nominal optimum, exact Price of Robustness (epsilon = 0)

Robust = joint COA-box AND cook-yield [0.88, 0.92] uncertainty. Nominal = CSV `_nom`
compositions at a single nominal yield Y = 0.90. Both in USD/kg raw batch. -/

/-- Robust optimum: ${robust_float}/kg raw batch (COA box × yield interval). -/
def robustCert : PrimalDualCert := {robust}
/-- Nominal optimum: ${nominal_float}/kg raw batch (nominal COA, Y = 0.90). -/
def nominalCert : PrimalDualCert := {nominal}

theorem caseA_robust_optimal : checkRobustOptimal L ings robustCert = true := by decide +kernel
theorem caseA_nominal_optimal :
    checkRobustOptimal (nominalLimits L yNom) (nominalIngs ings noms) nominalCert = true := by
  decide +kernel

/-- The robust optimum blend passes the full COA box and yield interval. -/
theorem caseA_verified : evaluate L (blendOf ings (Vec.ofList robustCert.primal)) = .verified := by
  decide +kernel

theorem caseA_box_compliant :
    ∀ (r : List Comp) (Y : Rat), Realizes (blendOf ings (Vec.ofList robustCert.primal)) r →
      inInterval Y L.cookYield → Compliant L (blendOf ings (Vec.ofList robustCert.primal)) r Y :=
  evaluate_verified_sound caseA_verified

/-- No blend of these ingredients that meets the robust endpoints is cheaper. -/
theorem caseA_robust_min_cost :
    ∀ x' : Vec, RobustEndpoints L (blendOf ings x') →
      lpCost ings (Vec.ofList robustCert.primal) ≤ lpCost ings x' + 0 :=
  (checkRobustOptimal_sound caseA_robust_optimal).2.2

/-- **Price of Robustness** = robust optimum - nominal optimum = ${por_float}/kg raw batch
    (exact; joint COA + yield uncertainty vs. nominal COA at Y = 0.90). -/
theorem caseA_price_of_robustness : robustCert.primalObj - nominalCert.primalObj = {por} := by
  decide +kernel

/-- P3-01: the premium is certified, nominal compositions in their COA boxes, Y = 0.90 inside
    the yield interval, both certificates epsilon = 0, optimal and valid. -/
theorem caseA_price_of_robustness_certified :
    checkPriceOfRobustness L ings noms yNom robustCert nominalCert = true := by
  decide +kernel

theorem caseA_epsilon_zero : robustCert.epsilon = 0 ∧ nominalCert.epsilon = 0 := ⟨rfl, rfl⟩

/-! ## Case B: nominal passes, robust fails, explicit adversarial lot -/

/-- The nominal-optimal weights over the real COA boxes. -/
def nominalBlend : Blend := blendOf ings (Vec.ofList nominalCert.primal)

/-- At nominal COA and nominal yield the nominal blend is compliant. -/
theorem caseB_nominal_compliant :
    Compliant L (blendOf (nominalIngs ings noms) (Vec.ofList nominalCert.primal)) noms yNom :=
  boxRobust (checkRobustOptimal_sound caseA_nominal_optimal).1 noms yNom
    (checkRealizes_sound _ _ (by decide +kernel)) (by unfold inInterval; decide +kernel)

theorem caseB_robust_fails : evaluate L nominalBlend = .indeterminate := by decide +kernel

/-- Adversarial lot: one composition per ingredient, inside its COA box, and a yield. -/
def advLot : List Comp := [{lot}]
def advY : Rat := {yadv}

theorem caseB_lot_in_box : Realizes nominalBlend advLot :=
  checkRealizes_sound _ _ (by decide +kernel)
theorem caseB_yield_in_range : inInterval advY L.cookYield := by unfold inInterval; decide +kernel

/-- P3-06: every lot composition is mass-closed, fat + moisture + protein + salt ≤ 1. -/
theorem caseB_lot_mass_closed :
    advLot.all (fun c => decide (c.fat + c.moisture + c.protein + c.salt ≤ 1)) = true := by
  decide +kernel

/-- The lot breaks {conj_label} (joint COA + yield). -/
theorem caseB_not_compliant : ¬ Compliant L nominalBlend advLot advY := by
  intro h
  simp only [Compliant] at h
  exact absurd h{conj_path} (by decide +kernel)

/-- P3-06 yield only: nominal compositions (in the boxes) at Y = advY break {yo_label}. -/
theorem caseB_yield_only_fails :
    Realizes nominalBlend noms ∧ ¬ Compliant L nominalBlend noms advY := by
  refine ⟨checkRealizes_sound _ _ (by decide +kernel), fun h => ?_⟩
  simp only [Compliant] at h
  exact absurd h{yo_path} (by decide +kernel)

/-- P3-06 COA only: the lot at the nominal yield Y = 0.90 breaks {co_label}. -/
theorem caseB_coa_only_fails :
    inInterval yNom L.cookYield ∧ ¬ Compliant L nominalBlend advLot yNom := by
  refine ⟨by unfold inInterval; decide +kernel, fun h => ?_⟩
  simp only [Compliant] at h
  exact absurd h{co_path} (by decide +kernel)

/-! ## Case C: widened COA variance, verified Farkas ray on the canonical LP

Scope (P3-02): the infeasibility holds only for this declared independent COA box. It does not
claim any real lot of beef at 8% protein exists; the box ignores composition coupling. -/

def caseCBeefProteinMin : Rat := {beef_pmin}
def caseCPorkProteinMin : Rat := {pork_pmin}

/-- Case C input built from `ings`: only the two meat protein lower bounds change. -/
def widenProteinMin (xs : List IngredientBox) : List IngredientBox :=
  xs.map fun i =>
    if i.name = "beef_80_20" then {{ i with protein := ⟨caseCBeefProteinMin, i.protein.hi⟩ }}
    else if i.name = "pork_50_50" then {{ i with protein := ⟨caseCPorkProteinMin, i.protein.hi⟩ }}
    else i

/-- Meat protein lower bounds widened (beef {beef_pmin}, pork {pork_pmin}). -/
def widened : List IngredientBox := [
  {wide}]

def caseCRay : FarkasCert := ⟨{ray}⟩

/-- P3-04: the widened box is exactly `ings` with the declared protein minima. -/
theorem caseC_widened_spec : widened = widenProteinMin ings := by decide +kernel

theorem caseC_ray_checks :
    checkFarkasIneq (buildRobustLP L widened).m (buildRobustLP L widened).n
      (buildRobustLP L widened).A (buildRobustLP L widened).b caseCRay = true := by
  decide +kernel

theorem caseC_no_robust_blend : ∀ x : Vec, ¬ RobustEndpoints L (blendOf widened x) :=
  robustLP_farkas_sound caseC_ray_checks

theorem caseC_verdict : evaluateWithFarkas L widened robustCert.primal caseCRay = .infeasible := by
  decide +kernel

theorem caseC_no_checkRobust_blend : ∀ x : Vec, checkRobust L (blendOf widened x) = false :=
  (evaluate_infeasible_sound caseC_verdict).2

/-! ## Case D: meatless soy-water slurry, rejected three independent ways -/

def caseDWeights : List Rat := {caseD}
def caseD : Blend := blendOf ings (Vec.ofList caseDWeights)

/-- P3-04: Case D is exactly the meatless slurry 0% beef, 0% pork, 76.8% water, 20% SPI,
    1.7% salt, 1.5% seasoning. -/
theorem caseD_identity : caseDWeights = {caseD_recipe} := by decide +kernel
theorem caseD_meatless : roleSum .skeletalMeat caseD = 0 := by decide +kernel

theorem caseD_valid_input : checkValid L caseD = true := by decide +kernel
theorem caseD_rejected : evaluate L caseD = .indeterminate := by decide +kernel
theorem caseD_meat_floor : decide (L.minSkeletalMeat ≤ roleSum .skeletalMeat caseD) = false := by
  decide +kernel
theorem caseD_spi_cap :
    affineUpperB (roleSum .binderSPI caseD) 0 L.maxFinishedSPI L.cookYield = false := by
  decide +kernel
theorem caseD_added_water :
    affineUpperB (upperSum branch2K caseD) 1
      (L.maxFatPlusAddedWater - 1 + 4 * L.group2Allowance) L.cookYield = false := by
  decide +kernel
/-- Case D alone is not a Farkas witness: the robust LP over these ingredients is feasible. -/
theorem caseD_not_infeasible :
    evaluateWithFarkas L ings caseDWeights caseCRay = .indeterminate := by decide +kernel

/-! ## Tampered matrix (RT-07): same size, one altered coefficient -/

/-- Canonical robust LP with entry ({t_row}, {t_col}) (pork in the 30% fat row at Y_lo) altered. -/
def tamperedA : Mat := fun i j =>
  if i = {t_row} ∧ j = {t_col} then {t_val} else (buildRobustLP L ings).A i j

/-- Exact optimal certificate for the tampered LP. -/
def tamperedCert : PrimalDualCert := {tampered}

theorem tamper_differs : tamperedA {t_row} {t_col} ≠ (buildRobustLP L ings).A {t_row} {t_col} := by
  decide +kernel
theorem tamper_checks_on_tampered_matrix :
    checkPrimalDual {m} {n} tamperedA (buildRobustLP L ings).b (buildRobustLP L ings).c tamperedCert = true := by
  decide +kernel
theorem tamper_rejected_by_canonical_lp : checkRobustOptimal L ings tamperedCert = false := by
  decide +kernel
theorem tamper_blend_not_robust :
    evaluate L (blendOf ings (Vec.ofList tamperedCert.primal)) = .indeterminate := by
  decide +kernel

end RobustFormulation.Witnesses
'''


# ---------------------------------------------------------------------------
# Phase 4: coupled mass-closure simplex (CoupledSimplex.lean), Phase4Witnesses.lean
# ---------------------------------------------------------------------------


#: P4-02: printed with every --emit-phase4 run. Optimal blends sit on active constraints, so a
#: rounded display value can fail an exact limit by a hair.
ROUNDING_WARNING = ("Rounded percentages are display-only. Re-verify any rounded or discretized "
                    "recipe in exact Rat (evaluateFrozenCoupledBenchmark, or coupled_feasible here) "
                    "before claiming it verified.")


def coupled_feasible(lim: Limits, ings: list[Ingredient], x) -> bool:
    """Exact check of a weight vector on the canonical coupled LP: x >= 0, sum = 1 (rows 0-1)
    and every coupled row. Use it on rounded recipes (P4-02)."""
    x = [Fraction(v) for v in x]
    if len(x) != len(ings) or any(v < 0 for v in x):
        return False
    lp = build_coupled_robust_lp(lim, ings)
    return all(lhs >= rhs for lhs, rhs in zip(mat_vec(lp.A, x), lp.b))


def round_display(x, places: int) -> list[Fraction]:
    """Round each weight to `places` decimals (display only; never certified)."""
    return [Fraction(round(Fraction(v) * 10 ** places), 10 ** places) for v in x]


def unphysical_corner(lim: Limits, ings, x):
    """Box corner (no mass closure) that maximizes the 318.22(b) branch 2 functional per
    ingredient, at Y_hi: fat and moisture at max, non-Group-2 protein at min, salt at min."""
    comps = []
    for i in ings:
        comps.append((i.fat[1], i.moisture[1], i.protein[0], i.salt[0]))
    conj = compliance_conjuncts(lim, ings, x, comps, lim.y_hi)
    if conj[7]:
        raise ValueError("box corner does not break fat + added water")
    over = [k for k, c in enumerate(comps) if not mass_closed(c)]
    if not over:
        raise ValueError("corner lot is mass-closed; Phase 4 would be unsound")
    return comps, over


def render_phase4(csv_path: Path) -> tuple:
    lim = DEFAULT_LIMITS
    ings = load_ingredients(csv_path)
    check_coupled_inputs(ings)
    y_nom = (lim.y_lo + lim.y_hi) / 2

    # Coupled Case A, against the v1 nominal certificate (point boxes: same matrix)
    clp = build_coupled_robust_lp(lim, ings)
    res = highs(clp)
    if res.status != 0:
        raise ValueError(f"coupled robust LP not solved: {res.message}")
    coupled = exact_vertex(clp, res)
    rlp = build_robust_lp(lim, ings)
    robust = exact_vertex(rlp, highs(rlp))
    nlp = build_nominal_lp(lim, ings, y_nom)
    nominal = exact_vertex(nlp, highs(nlp))
    cnlp = build_coupled_nominal_lp(lim, ings, y_nom)
    if not (cnlp.A == nlp.A and cnlp.b == nlp.b and check_primal_dual(cnlp, nominal)):
        raise ValueError("v1 nominal certificate does not check on the coupled nominal LP")
    if not all(sum(c) <= 1 for c in (i.nominal for i in ings)):
        raise ValueError("nominal compositions are not mass-closed")
    por = coupled.obj - nominal.obj
    saving = robust.obj - coupled.obj

    # Strict separation: the coupled optimum fails exactly the v1 rows below
    v1_lhs = mat_vec(rlp.A, coupled.x)
    v1_failed = [i for i in range(ROBUST_M) if v1_lhs[i] < rlp.b[i]]
    if not v1_failed:
        raise ValueError("coupled optimum already passes v1; no separation")
    lot, over = unphysical_corner(lim, ings, coupled.x)

    # Coupled Case C: Witnesses.widened under mass closure
    wide = widen(ings)
    check_coupled_inputs(wide)
    wlp = build_coupled_robust_lp(lim, wide)
    if highs(wlp).status != 2:
        raise ValueError("coupled Case C LP is feasible; emit a conditional check instead")
    ray = farkas_ray(wlp)

    # Tamper: same coefficient as v1 (pork, fat row at Y_lo), binding at the coupled optimum
    pork = next(j for j, i in enumerate(ings) if i.name == "pork_50_50")
    t_row = 8
    if clp.b[t_row] != dot(clp.A[t_row], coupled.x):
        raise ValueError("coupled tamper row is not binding")
    t_val = clp.A[t_row][pork] + Fraction(1, 10)
    tA = [list(r) for r in clp.A]
    tA[t_row][pork] = t_val
    tampered = exact_vertex(LP(tA, clp.b, clp.c), highs(LP(tA, clp.b, clp.c)))
    if check_primal_dual(clp, tampered):
        raise ValueError("tampered certificate unexpectedly checks on the coupled LP")

    path7 = ".2" * 7 + ".1"
    text = LEAN_TEMPLATE_P4.format(
        provenance=csv_provenance(csv_path, "sausage_ingredients.csv"),
        coupled=lean_cert(coupled), coupled_obj=q(coupled.obj), ynom=q(y_nom),
        coupled_float=f"{float(coupled.obj):.6f}", por=q(por), por_float=f"{float(por):.6f}",
        por_pct=f"{float(por / nominal.obj) * 100:.2f}", saving=q(saving),
        saving_float=f"{float(saving):.6f}",
        saving_pct=f"{float(saving / (robust.obj - nominal.obj)) * 100:.2f}",
        v1_failed=", ".join(str(i) for i in v1_failed),
        v1_failed_list="[" + ", ".join(str(i) for i in v1_failed) + "]",
        lot=", ".join(lean_comp(c) for c in lot), over_comp=lean_comp(lot[over[0]]),
        over_name=ings[over[0]].name, over_pct=f"{float(sum(lot[over[0]])) * 100:g}",
        yhi=q(lim.y_hi), conj_path=path7, ray=qlist(ray), t_row=t_row, t_col=pork,
        t_val=q(t_val), tampered=lean_cert(tampered), m=ROBUST_M, n=len(ings),
    )
    return text, {"coupled_obj": coupled.obj, "nominal_obj": nominal.obj, "robust_obj": robust.obj,
            "por": por, "saving": saving, "coupled_x": coupled.x, "v1_failed_rows": v1_failed,
            "corner_lot": lot, "corner_over": over, "ray": ray, "tampered_x": tampered.x}


LEAN_TEMPLATE_P4 = """-- GENERATED by python/solve_and_emit.py --emit-phase4 from {provenance}.
-- Do not edit by hand. Phase 4 (SPEC.md §7): every ingredient lot is mass-closed,
-- fat + moisture + protein + salt <= 1, inside its COA box. Other scope as Witnesses.lean
-- (moisture-only cook shrink, the listed limits, SPEC.md §5 exclusions). HiGHS only chooses a
-- basis; exact rational certificates are rebuilt in Python and re-checked by the kernel.
-- Units: costs are USD per kg of RAW batch (before cook shrink).
-- Rounded decimal tables are display-only (P4-02): a rounded or discretized recipe must pass
-- `evaluateFrozenCoupledBenchmark` in exact Rat before it is called verified.
import RobustFormulation.CoupledSimplex
import RobustFormulation.Witnesses

namespace RobustFormulation.Phase4Witnesses
open RobustFormulation RobustFormulation.Witnesses

set_option maxHeartbeats 16000000

/-! ## Coupled Case A: optimum and exact Price of Robustness (epsilon = 0)

Same ingredients, limits, nominal compositions and nominal yield as `Witnesses`. The nominal
certificate is `Witnesses.nominalCert`: on point boxes the coupled and v1 LPs coincide. -/

/-- Coupled robust optimum: ${coupled_float}/kg raw batch (mass-closed COA box x yield interval). -/
def coupledRobustCert : PrimalDualCert := {coupled}

theorem coupledA_robust_optimal : checkCoupledRobustOptimal L ings coupledRobustCert = true := by
  decide +kernel
theorem coupledA_nominal_optimal :
    checkCoupledRobustOptimal (nominalLimits L yNom) (nominalIngs ings noms) nominalCert = true := by
  decide +kernel

/-- Mass-closed nominal compositions in their boxes, Y = 0.90 in range, both certificates
    epsilon = 0, optimal on their canonical coupled LPs, and valid. -/
theorem coupledA_price_of_robustness_certified :
    checkCoupledPriceOfRobustness L ings noms yNom coupledRobustCert nominalCert = true := by
  decide +kernel

/-- P4-03: the designated benchmark Price of Robustness. Limits `L` (`defaultFSISLimits`),
    ingredients `Witnesses.ings`, nominals `Witnesses.noms` and nominal yield `Witnesses.yNom` =
    {ynom} are fixed; only the two certificates are inputs, and both must have epsilon = 0. -/
def checkDesignatedCoupledPoR (rob nom : PrimalDualCert) : Bool :=
  checkCoupledPriceOfRobustness L ings noms yNom rob nom

theorem designated_bindings : L = defaultFSISLimits ∧ yNom = {ynom} := ⟨rfl, rfl⟩

theorem coupledA_designated_por_certified :
    checkDesignatedCoupledPoR coupledRobustCert nominalCert = true := by
  decide +kernel

theorem checkDesignatedCoupledPoR_sound {{rob nom : PrimalDualCert}}
    (h : checkDesignatedCoupledPoR rob nom = true) :
    rob.epsilon = 0 ∧ nom.epsilon = 0 ∧
    (∀ x' : Vec, CoupledEndpoints L (blendOf ings x') →
      lpCost ings (Vec.ofList rob.primal) ≤ lpCost ings x') ∧
    (∀ x' : Vec,
      CoupledEndpoints (nominalLimits L yNom) (blendOf (nominalIngs ings noms) x') →
        lpCost (nominalIngs ings noms) (Vec.ofList nom.primal) ≤
          lpCost (nominalIngs ings noms) x') :=
  have s := checkCoupledPriceOfRobustness_sound h
  ⟨s.2.2.1, s.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2⟩

theorem coupledA_optimum : coupledRobustCert.primalObj = {coupled_obj} := by decide +kernel

/-- **Coupled Price of Robustness** = ${por_float}/kg raw batch (+{por_pct}% over nominal). -/
theorem coupledA_price_of_robustness :
    coupledRobustCert.primalObj - nominalCert.primalObj = {por} := by
  decide +kernel

/-- **Box over-conservatism removed** = v1 box optimum - coupled optimum = ${saving_float}/kg
    raw batch ({saving_pct}% of the v1 box premium). -/
theorem coupledA_box_savings : robustCert.primalObj - coupledRobustCert.primalObj = {saving} := by
  decide +kernel

/-- No blend of these ingredients that meets the coupled endpoints is cheaper. -/
theorem coupledA_min_cost :
    ∀ x' : Vec, CoupledEndpoints L (blendOf ings x') →
      lpCost ings (Vec.ofList coupledRobustCert.primal) ≤ lpCost ings x' :=
  (checkCoupledPriceOfRobustness_sound coupledA_price_of_robustness_certified).2.2.2.2.2.2.1

/-! ## Strict separation: coupled-verified, v1-indeterminate -/

def coupledBlend : Blend := blendOf ings (Vec.ofList coupledRobustCert.primal)

theorem separation_coupled_verified : evaluateCoupled L coupledBlend = .verified := by
  decide +kernel
theorem separation_v1_indeterminate : evaluate L coupledBlend = .indeterminate := by
  decide +kernel
theorem separation_v1_valid : checkValid L coupledBlend = true := by decide +kernel

/-- On the v1 canonical LP the coupled optimum fails exactly rows {v1_failed}. -/
theorem separation_v1_failed_rows :
    (List.range {m}).filter (fun i => !decide ((buildRobustLP L ings).b i ≤
      mulVec (buildRobustLP L ings).A {n} (Vec.ofList coupledRobustCert.primal) i)) = {v1_failed_list} := by
  decide +kernel

theorem coupledBlend_compliant :
    ∀ (r : List Comp) (Y : Rat), RealizesCoupled coupledBlend r → inInterval Y L.cookYield →
      Compliant L coupledBlend r Y :=
  evaluateCoupled_verified_sound separation_coupled_verified

/-- Box corner per ingredient (fat and moisture at max, protein and salt at min). It is inside
    every COA box but not mass-closed: {over_name} sums to {over_pct}%. -/
def unphysicalCornerLot : List Comp := [{lot}]

theorem corner_realizes : Realizes coupledBlend unphysicalCornerLot :=
  checkRealizes_sound _ _ (by decide +kernel)

theorem corner_not_mass_closed : ∃ c ∈ unphysicalCornerLot, ¬ c.MassClosed :=
  ⟨{over_comp}, by decide +kernel, by unfold Comp.MassClosed; decide +kernel⟩

/-- The corner lot breaks fat + added water <= 40% (9 CFR 319.180(a), 318.22(b)) at Y = {yhi},
    which is why v1 cannot verify the blend. -/
theorem corner_not_compliant : ¬ Compliant L coupledBlend unphysicalCornerLot {yhi} := by
  intro h
  simp only [Compliant] at h
  exact absurd h{conj_path} (by decide +kernel)

/-- Phase 4 accepts the blend soundly: the failing lot is not a coupled realization. -/
theorem corner_not_coupled : ¬ RealizesCoupled coupledBlend unphysicalCornerLot := fun h =>
  corner_not_compliant (coupledBlend_compliant _ _ h (by unfold inInterval; decide +kernel))

/-! ## Coupled Case C: `Witnesses.widened` stays infeasible under mass closure -/

/-- The widened boxes are non-empty under mass closure (lower corners sum to at most 1). -/
theorem coupledC_widened_nonempty :
    widened.all (fun i => decide (i.fat.lo + i.moisture.lo + i.protein.lo + i.salt.lo ≤ 1)) = true := by
  decide +kernel

def coupledCaseCRay : FarkasCert := ⟨{ray}⟩

theorem coupledC_ray_checks :
    checkFarkasIneq (buildCoupledRobustLP L widened).m (buildCoupledRobustLP L widened).n
      (buildCoupledRobustLP L widened).A (buildCoupledRobustLP L widened).b coupledCaseCRay = true := by
  decide +kernel

theorem coupledC_no_coupled_blend : ∀ x : Vec, ¬ CoupledEndpoints L (blendOf widened x) :=
  coupledRobustLP_farkas_sound coupledC_ray_checks

theorem coupledC_verdict :
    evaluateCoupledWithFarkas L widened coupledRobustCert.primal coupledCaseCRay = .infeasible := by
  decide +kernel

/-! ## Tampered coupled matrix: same size, one altered coefficient -/

/-- Canonical coupled LP with entry ({t_row}, {t_col}) (pork in the 30% fat row at Y_lo) altered. -/
def coupledTamperedA : Mat := fun i j =>
  if i = {t_row} ∧ j = {t_col} then {t_val} else (buildCoupledRobustLP L ings).A i j

def coupledTamperedCert : PrimalDualCert := {tampered}

theorem coupledTamper_differs : coupledTamperedA {t_row} {t_col} ≠ (buildCoupledRobustLP L ings).A {t_row} {t_col} := by
  decide +kernel
theorem coupledTamper_checks_on_tampered_matrix :
    checkPrimalDual {m} {n} coupledTamperedA (buildCoupledRobustLP L ings).b
      (buildCoupledRobustLP L ings).c coupledTamperedCert = true := by
  decide +kernel
theorem coupledTamper_rejected_by_canonical_lp :
    checkCoupledRobustOptimal L ings coupledTamperedCert = false := by
  decide +kernel

end RobustFormulation.Phase4Witnesses
"""


# ---------------------------------------------------------------------------
# Phase 5: residual slab, operational margins, weighing robustness (SPEC.md §8)
# ---------------------------------------------------------------------------

P5_CSV = Path("data/sausage_ingredients_p5.csv")


def validate_p5_csv(csv_path: Path) -> list[dict[str, str]]:
    """v1 validation plus the residual columns: 0 <= r_min <= r_nom <= r_max <= 1, exact
    five-part nominal closure (fat_nom + moisture_nom + protein_nom + salt_nom + residual_nom
    == 1), and a non-empty slab (sum(min) <= 1 - r_min, sum(max) >= 1 - r_max).

    Exact closure is the contract for this synthetic benchmark CSV, where residual_nom is
    defined as the non-measured mass complement (P5-04). Independent multi-assay lab sheets
    (fat, moisture, protein and ash measured separately, each with analytical error and
    rounding) do not sum to exactly 1; feeding those in needs a declared residual-by-difference
    or analytical-error reconciliation convention first."""
    rows = validate_csv(csv_path)
    errors = []
    for idx, row in enumerate(rows, start=2):
        name = row["ingredient"].strip()
        try:
            lo, nom, hi = (parse_decimal(row.get(f"residual_{k}")) for k in ("min", "nom", "max"))
        except ValueError as exc:
            errors.append(f"Row {idx} ({name}) residual: {exc}")
            continue
        if not (0 <= lo <= nom <= hi <= 1):
            errors.append(f"Row {idx} ({name}) residual: invalid bounds [{lo}, {nom}, {hi}]")
        noms = sum(parse_decimal(row[f"{f}_nom"]) for f in COMPONENTIAL_FIELDS)
        if noms + nom != 1:
            errors.append(f"Row {idx} ({name}): nominal closure {noms} + residual_nom {nom} != 1")
        mins = sum(parse_decimal(row[f"{f}_min"]) for f in COMPONENTIAL_FIELDS)
        maxs = sum(parse_decimal(row[f"{f}_max"]) for f in COMPONENTIAL_FIELDS)
        if not (mins <= 1 - lo and maxs >= 1 - hi):
            errors.append(f"Row {idx} ({name}): empty slab (sum min {mins}, sum max {maxs})")
    if errors:
        raise ValueError("Phase 5 CSV validation failed:\n  " + "\n  ".join(errors))
    return rows


@dataclass(frozen=True)
class SlabIngredient:
    """Mirror of Lean `SlabIngredientBox`."""

    ing: Ingredient
    residual: tuple[Fraction, Fraction]


def load_slab_ingredients(csv_path: Path) -> list[SlabIngredient]:
    rows = validate_p5_csv(csv_path)
    ings = load_ingredients(csv_path)
    return [SlabIngredient(i, (Fraction(parse_decimal(r["residual_min"])),
                               Fraction(parse_decimal(r["residual_max"]))))
            for i, r in zip(ings, rows)]


def box_upper(k, lo, hi) -> Fraction:
    """Lean `boxUpper`."""
    return sum(((ki * h) if ki >= 0 else (ki * l) for ki, l, h in zip(k, lo, hi)), Fraction(0))


def slab_upper_vec(k, lo, hi, s_lo, s_hi) -> Fraction:
    """Lean `slabUpper`: least dual value over lambda in {0} + {k_i}."""
    def cand(lam):
        return (lam * s_hi if lam >= 0 else lam * s_lo) + box_upper([ki - lam for ki in k], lo, hi)
    best = cand(Fraction(0))
    for lam in k:
        best = min(best, cand(Fraction(lam)))
    return best


def slab_box(si: SlabIngredient):
    i = si.ing
    return ([i.fat[0], i.moisture[0], i.protein[0], i.salt[0]],
            [i.fat[1], i.moisture[1], i.protein[1], i.salt[1]],
            1 - si.residual[1], 1 - si.residual[0])


def slab_upper(name: str, si: SlabIngredient) -> Fraction:
    lo, hi, s_lo, s_hi = slab_box(si)
    return slab_upper_vec([Fraction(c) for c in kappa(name, si.ing)], lo, hi, s_lo, s_hi)


def slab_lower(name: str, si: SlabIngredient) -> Fraction:
    lo, hi, s_lo, s_hi = slab_box(si)
    return -slab_upper_vec([-Fraction(c) for c in kappa(name, si.ing)], lo, hi, s_lo, s_hi)


def unit_interval(iv) -> bool:
    """Lean `checkUnitInterval`."""
    return 0 <= iv[0] <= iv[1] <= 1


def line_valid(ing: Ingredient) -> bool:
    """Lean `checkLineValid` (the weight-sign part is checked on the blend)."""
    return (ing.cost >= 0 and all(unit_interval(iv) for iv in
            (ing.fat, ing.moisture, ing.protein, ing.salt))
            and role_group_valid(ing.role, ing.group, ing.protein[0] == 0 and ing.protein[1] == 0))


def limits_valid(lim: Limits) -> bool:
    """Lean `checkYieldGuard lim.cookYield && checkLimitsValid lim`."""
    unit = (lim.max_fat, lim.max_fat_plus_aw, lim.min_protein, lim.min_salt, lim.max_salt,
            lim.seasoning_target, lim.max_spi, lim.group2_allowance, lim.min_skeletal_meat,
            lim.max_poultry_excl_water)
    return (0 < lim.y_lo <= lim.y_hi <= 1 and all(0 <= Fraction(v) <= 1 for v in unit)
            and lim.min_salt <= lim.max_salt)


def slab_duplicates_consistent(ings: list[SlabIngredient]) -> bool:
    """Lean `checkSlabDuplicatesConsistent`: lines sharing a name agree on role, group, every
    COA interval, cost and residual. Consistent splits stay allowed."""
    def meta(s):
        i = s.ing
        return (i.role, i.group, i.fat, i.moisture, i.protein, i.salt, i.cost, s.residual)
    return all(a.ing.name != b.ing.name or meta(a) == meta(b) for a in ings for b in ings)


def slab_line_valid(si: SlabIngredient) -> bool:
    """Lean `checkSlabLineValid`: `checkCoupledLineValid`, unit residual, valid slab box."""
    lo, hi, s_lo, s_hi = slab_box(si)
    return (line_valid(si.ing) and coupled_line_valid(si.ing)
            and 0 <= si.residual[0] <= si.residual[1] <= 1
            and all(a <= b for a, b in zip(lo, hi)) and s_lo <= s_hi
            and sum(lo) <= s_hi and s_lo <= sum(hi))


def slab_rows(lim: Limits, ings: list[SlabIngredient]) -> list[tuple[list[Fraction], Fraction]]:
    """Exact mirror of Lean `slabRow` (22 rows)."""
    lo, hi = lim.y_lo, lim.y_hi
    L, g, P = lim.max_fat_plus_aw, lim.group2_allowance, lim.max_poultry_excl_water

    def row(f, rhs):
        return ([Fraction(f(si)) for si in ings], Fraction(rhs))

    ri = role_ind
    rows = [
        row(lambda s: 1, 1), row(lambda s: -1, -1),
        row(lambda s: ri("skeletal_meat", s.ing), lim.min_skeletal_meat),
        row(lambda s: -ri("poultry_meat", s.ing) - P * ri("water_ice", s.ing), -P),
        row(lambda s: ri("seasoning", s.ing), lim.seasoning_target),
        row(lambda s: -ri("seasoning", s.ing), -lim.seasoning_target),
    ]
    for y in (lo, hi):
        rows.append(row(lambda s: -ri("binder_spi", s.ing), -(lim.max_spi * y)))
    for y in (lo, hi):
        rows.append(row(lambda s: -slab_upper("fat", s), -(lim.max_fat * y)))
    for y in (lo, hi):
        rows.append(row(lambda s: -slab_upper("branch1", s), -(1 + (L - 1) * y)))
    for y in (lo, hi):
        rows.append(row(lambda s: -slab_upper("branch2", s), -(1 + (L - 1 + 4 * g) * y)))
    for y in (lo, hi):
        rows.append(row(lambda s: slab_lower("protein", s), lim.min_protein * y))
    for y in (lo, hi):
        rows.append(row(lambda s: slab_lower("salt", s), lim.min_salt * y))
    for y in (lo, hi):
        rows.append(row(lambda s: -slab_upper("salt", s), -(lim.max_salt * y)))
    for y in (lo, hi):
        rows.append(row(lambda s: slab_lower("moisture", s), 1 - y))
    assert len(rows) == ROBUST_M
    return rows


def lp_from_rows(rows, ings: list[SlabIngredient]) -> LP:
    return LP([r[0] for r in rows], [r[1] for r in rows], [s.ing.cost for s in ings])


def build_slab_robust_lp(lim: Limits, ings: list[SlabIngredient]) -> LP:
    return lp_from_rows(slab_rows(lim, ings), ings)


def nominal_slab(si: SlabIngredient) -> SlabIngredient:
    return SlabIngredient(nominal_ingredient(si.ing), si.residual)


def build_slab_nominal_lp(lim: Limits, ings: list[SlabIngredient], y_nom: Fraction) -> LP:
    return build_slab_robust_lp(replace(lim, y_lo=y_nom, y_hi=y_nom), [nominal_slab(s) for s in ings])


SCALE_M = 24
SHIFT_FREE_ROWS = (0, 1, 4, 5)


@dataclass(frozen=True)
class Margins:
    """Mirror of Lean `MarginSpec`."""

    fat: Fraction
    faw: Fraction
    protein: Fraction
    salt_lo: Fraction
    salt_hi: Fraction
    yield_lo: Fraction
    yield_hi: Fraction


DEFAULT_MARGINS = Margins(Fraction(25, 10000), Fraction(25, 10000), Fraction(25, 10000),
                          Fraction(0), Fraction(0), Fraction(5, 1000), Fraction(5, 1000))
DEFAULT_TAUS = (Fraction(5, 10000),) * 3 + (Fraction(1, 10000),) * 3
DEFAULT_BAND = Fraction(5, 10000)
DEFAULT_BATCH_KG = Fraction(100)


def tighten_limits(lim: Limits, m: Margins) -> Limits:
    """Mirror of Lean `tightenLimits`."""
    return replace(lim, max_fat=lim.max_fat - m.fat, max_fat_plus_aw=lim.max_fat_plus_aw - m.faw,
                   min_protein=lim.min_protein + m.protein, min_salt=lim.min_salt + m.salt_lo,
                   max_salt=lim.max_salt - m.salt_hi, y_lo=lim.y_lo - m.yield_lo,
                   y_hi=lim.y_hi + m.yield_hi)


def margins_valid(lim: Limits, m: Margins) -> bool:
    """Lean `checkMarginsValid`: non-negative margins and valid tightened limits."""
    nonneg = all(v >= 0 for v in (m.fat, m.faw, m.protein, m.salt_lo, m.salt_hi,
                                  m.yield_lo, m.yield_hi))
    return nonneg and limits_valid(tighten_limits(lim, m))


def checked_tighten_limits(lim: Limits, m: Margins) -> Limits:
    """`tighten_limits` guarded by `margins_valid` (P5-07)."""
    if not margins_valid(lim, m):
        raise ValueError("margins negative or tightened limits invalid")
    return tighten_limits(lim, m)


def real_rows(lim: Limits, ings: list[SlabIngredient], band: Fraction):
    """Lean `realRow`: slab rows 0-21 plus realized seasoning band rows 22-23."""
    rows = slab_rows(lim, ings)
    seas = [role_ind("seasoning", s.ing) for s in ings]
    rows.append((seas, lim.seasoning_target - band))
    rows.append(([-v for v in seas], -(lim.seasoning_target + band)))
    return rows


def qabs(d: Fraction) -> Fraction:
    return d if d >= 0 else -d


def scale_valid(ings: list[SlabIngredient], taus, band, batch) -> bool:
    """Lean `checkScaleValid`: one non-negative tolerance per line, sum < 1, band >= 0,
    positive batch mass. Length is strict, so `zip` can never truncate silently."""
    taus = [Fraction(t) for t in taus]
    return (len(taus) == len(ings) and Fraction(batch) > 0 and all(t >= 0 for t in taus)
            and sum(taus, Fraction(0)) < 1 and Fraction(band) >= 0)


def require_scale_inputs(lim: Limits, ings: list[SlabIngredient], taus, band) -> None:
    if not limits_valid(lim):
        raise ValueError("invalid limits (yield guard or limit fractions)")
    if not all(slab_line_valid(s) for s in ings):
        raise ValueError("invalid slab line")
    if not slab_duplicates_consistent(ings):
        raise ValueError("duplicate ingredient names with inconsistent metadata or residual")
    if len(taus) != len(ings):
        raise ValueError(f"len(taus) = {len(taus)} != len(ings) = {len(ings)}")
    taus = [Fraction(t) for t in taus]
    if any(t < 0 for t in taus) or sum(taus, Fraction(0)) >= 1:
        raise ValueError("tolerances must be non-negative with sum < 1")
    if Fraction(band) < 0:
        raise ValueError("seasoning band must be non-negative")


def build_scale_slab_lp(lim: Limits, ings: list[SlabIngredient], taus, band: Fraction) -> LP:
    """Mirror of Lean `buildScaleSlabLP` (24 rows; rows 0, 1, 4, 5 unshifted). Raises
    `ValueError` on inputs `checkScaleSlabOptimal` would reject (P5-01)."""
    require_scale_inputs(lim, ings, taus, band)
    taus = [Fraction(t) for t in taus]
    out = []
    for i, (a, rhs) in enumerate(real_rows(lim, ings, band)):
        shift = Fraction(0) if i in SHIFT_FREE_ROWS else sum(
            (qabs(aj - rhs) * t for aj, t in zip(a, taus)), Fraction(0))
        out.append((a, rhs + shift))
    return lp_from_rows(out, ings)


def lower_term(d, lo, hi):
    return d * lo if d >= 0 else d * hi


def plant_inputs_valid(lim: Limits, ings: list[SlabIngredient], masses, taus, band, batch) -> bool:
    """Lean `checkPlantInputsValid` plus the `0 < sum(M - B tau)` guard of `checkPlantBatch`."""
    ings, masses, taus = _seq(ings, "ings"), _seq(masses, "masses"), _seq(taus, "taus")
    if len(masses) != len(ings) or len(taus) != len(ings):
        return False
    masses = [Fraction(m) for m in masses]
    taus = [Fraction(t) for t in taus]
    return (limits_valid(lim) and all(slab_line_valid(s) for s in ings)
            and slab_duplicates_consistent(ings) and scale_valid(ings, taus, band, batch)
            and all(m >= 0 for m in masses) and sum(masses, Fraction(0)) == Fraction(batch)
            and sum((m - Fraction(batch) * t for m, t in zip(masses, taus)), Fraction(0)) > 0)


def plant_batch_failures(lim: Limits, ings: list[SlabIngredient], masses, taus=None,
                         band=DEFAULT_BAND, batch=DEFAULT_BATCH_KG) -> list[int]:
    """Mirror of Lean `checkPlantRows`: shifted rows whose worst weighing breaks the row.
    Raises `ValueError` on malformed inputs (P5-01)."""
    taus = DEFAULT_TAUS if taus is None else taus
    ings, masses, taus = _seq(ings, "ings"), _seq(masses, "masses"), _seq(taus, "taus")
    if not plant_inputs_valid(lim, ings, masses, taus, band, batch):
        raise ValueError("malformed plant batch inputs (see checkPlantInputsValid)")
    masses = [Fraction(m) for m in masses]
    taus = [Fraction(t) for t in taus]
    batch = Fraction(batch)
    fails = []
    for i, (a, rhs) in enumerate(real_rows(lim, ings, band)):
        if i in SHIFT_FREE_ROWS:
            continue
        worst = sum((lower_term(aj - rhs, m - batch * t, m + batch * t)
                     for aj, m, t in zip(a, masses, taus)), Fraction(0))
        if worst < 0:
            fails.append(i)
    return fails


def check_plant_batch(lim: Limits, ings: list[SlabIngredient], masses, taus=None,
                      band=DEFAULT_BAND, batch=DEFAULT_BATCH_KG) -> bool:
    """Mirror of Lean `checkPlantBatch` (validity, exact target seasoning, positive minimum
    total, every shifted row at the worst weighing)."""
    taus = DEFAULT_TAUS if taus is None else taus
    ings, masses, taus = _seq(ings, "ings"), _seq(masses, "masses"), _seq(taus, "taus")
    if not plant_inputs_valid(lim, ings, masses, taus, band, batch):
        return False
    masses = [Fraction(m) for m in masses]
    total = sum(masses)
    seas = sum((m for m, s in zip(masses, ings) if s.ing.role == "seasoning"), Fraction(0))
    if seas / total != lim.seasoning_target:
        return False
    return not plant_batch_failures(lim, ings, masses, taus, band, batch)


#: Phase 5 Case C5: beef moisture max widened with the Case C protein drop (SPEC.md §8.4).
CASE_C5_BEEF_MOISTURE_MAX = Fraction(72, 100)
#: Phase 5 0.1 kg plant batch sheets (SPEC.md §8.4), kg per 100 kg batch.
BATCH_5B1 = tuple(Fraction(v) for v in ("40.9", "32.6", "21.7", "1.7", "1.6", "1.5"))
BATCH_5B2 = tuple(Fraction(v) for v in ("43.8", "30.7", "20.7", "1.7", "1.6", "1.5"))


def lean_slab(si: SlabIngredient) -> str:
    return f"⟨{lean_ing(si.ing)}, ⟨{q(si.residual[0])}, {q(si.residual[1])}⟩⟩"


def solve_exact(lp: LP) -> Certificate:
    res = highs(lp)
    if res.status != 0:
        raise ValueError(f"LP not solved: {res.message}")
    return exact_vertex(lp, res)


def render_phase5(csv_path: Path, v1_csv: Path = Path("data/sausage_ingredients.csv")) -> tuple:
    lim = DEFAULT_LIMITS
    ings = load_slab_ingredients(csv_path)
    if not all(slab_line_valid(s) for s in ings):
        raise ValueError("Phase 5 slab line invalid")
    v1 = load_ingredients(v1_csv)
    if [s.ing for s in ings] != [replace(i, nominal=s.ing.nominal) for i, s in zip(v1, ings)] or \
            [s.ing.nominal for s in ings] != [i.nominal for i in v1]:
        raise ValueError("Phase 5 COA boxes / nominals differ from the v1 CSV")
    y_nom = (lim.y_lo + lim.y_hi) / 2

    # 5a slab optimum and nominal
    slp = build_slab_robust_lp(lim, ings)
    slab = solve_exact(slp)
    nlp = build_slab_nominal_lp(lim, ings, y_nom)
    nominal = solve_exact(nlp)
    clp = build_coupled_robust_lp(lim, v1)
    coupled = solve_exact(clp)
    p4_lhs = mat_vec(clp.A, slab.x)
    p4_failed = [i for i in range(ROBUST_M) if p4_lhs[i] < clp.b[i]]

    # Case C rescue and Case C5
    wide = [SlabIngredient(w, s.residual) for w, s in zip(widen(v1), ings)]
    rescue = solve_exact(build_slab_robust_lp(lim, wide))
    wide5 = [replace(s, ing=replace(s.ing, moisture=(s.ing.moisture[0], CASE_C5_BEEF_MOISTURE_MAX)))
             if s.ing.name == "beef_80_20" else s for s in wide]
    c5lp = build_slab_robust_lp(lim, wide5)
    if highs(c5lp).status != 2:
        raise ValueError("Case C5 is not infeasible")
    c5ray = farkas_ray(c5lp)

    # 5b scale-robust optima and plant batches
    s1 = solve_exact(build_scale_slab_lp(lim, ings, DEFAULT_TAUS, DEFAULT_BAND))
    tl = checked_tighten_limits(lim, DEFAULT_MARGINS)
    s2 = solve_exact(build_scale_slab_lp(tl, ings, DEFAULT_TAUS, DEFAULT_BAND))
    for lim_, batch in ((lim, BATCH_5B1), (tl, BATCH_5B2)):
        if not check_plant_batch(lim_, ings, batch):
            raise ValueError(f"plant batch {batch} fails")
    cost = [s.ing.cost for s in ings]
    b1_cost = dot(cost, BATCH_5B1) / sum(BATCH_5B1)
    b2_cost = dot(cost, BATCH_5B2) / sum(BATCH_5B2)
    slab_masses = [x * DEFAULT_BATCH_KG for x in slab.x]
    slab_scale_fails = plant_batch_failures(lim, ings, slab_masses)
    slab_tight_fails = plant_batch_failures(tl, ings, slab_masses)

    tok = {
        "ings": ",\n  ".join(lean_slab(s) for s in ings),
        "noms": ", ".join(lean_comp(s.ing.nominal) for s in ings), "ynom": q(y_nom),
        "slab": lean_cert(slab), "slab_obj": q(slab.obj), "slab_float": f"{float(slab.obj):.6f}",
        "nominal": lean_cert(nominal),
        "por": q(slab.obj - nominal.obj), "por_float": f"{float(slab.obj - nominal.obj):.6f}",
        "vs_coupled": q(coupled.obj - slab.obj), "vs_coupled_float": f"{float(coupled.obj - slab.obj):.6f}",
        "p4_failed": "[" + ", ".join(str(i) for i in p4_failed) + "]",
        "rescue": lean_cert(rescue), "rescue_obj": q(rescue.obj), "rescue_float": f"{float(rescue.obj):.6f}",
        "c5_wmax": q(CASE_C5_BEEF_MOISTURE_MAX), "c5_ray": qlist(c5ray),
        "s1": lean_cert(s1), "s1_obj": q(s1.obj), "s1_float": f"{float(s1.obj):.6f}",
        "s2": lean_cert(s2), "s2_obj": q(s2.obj), "s2_float": f"{float(s2.obj):.6f}",
        "b1": qlist(BATCH_5B1), "b1_cost": q(b1_cost), "b1_float": f"{float(b1_cost):.6f}",
        "b2": qlist(BATCH_5B2), "b2_cost": q(b2_cost), "b2_float": f"{float(b2_cost):.6f}",
    }
    tok["provenance"] = csv_provenance(csv_path, "sausage_ingredients_p5.csv")
    v1_prov = csv_provenance(v1_csv, "sausage_ingredients.csv")
    if v1_prov != "data/sausage_ingredients.csv":
        tok["provenance"] += f"; v1 COA source {v1_prov}"
    text = _fill_template(LEAN_TEMPLATE_P5, tok)
    return text, {"slab_obj": slab.obj, "nominal_obj": nominal.obj, "coupled_obj": coupled.obj,
            "slab_x": slab.x, "p4_failed_rows": p4_failed, "rescue_obj": rescue.obj,
            "rescue_x": rescue.x, "c5_ray": c5ray, "s1_obj": s1.obj, "s1_x": s1.x,
            "s2_obj": s2.obj, "s2_x": s2.x, "b1_cost": b1_cost, "b2_cost": b2_cost,
            "slab_scale_fails": slab_scale_fails, "slab_tight_fails": slab_tight_fails}


LEAN_TEMPLATE_P5 = """-- GENERATED by python/solve_and_emit.py --emit-phase5 from @@provenance@@.
-- Do not edit by hand. Phase 5 (SPEC.md §8): every lot lies in its COA box with
-- 1 - r.hi <= fat + moisture + protein + salt <= 1 - r.lo (non-measured residual r), plus
-- operational margins, weighing tolerances and 0.1 kg plant batch sheets. Other scope as
-- Witnesses.lean (moisture-only cook shrink, SPEC.md §5 exclusions). HiGHS only chooses a basis;
-- exact rational certificates are rebuilt in Python and re-checked by the kernel.
-- Units: costs are USD per kg of RAW batch (before cook shrink); batch sheets in kg.
-- `L` is the modeled baseline: encoded 9 CFR 319.180 / 318.22 / 424.21 limits plus house specs,
-- under moisture-only cook shrink and the SPEC.md §5/§8 exclusions.
-- Seasoning: the sheet target is fixed at 1.5%; realized batch seasoning spans [1.45%, 1.55%].
-- Aggregate spice mass does not certify active curing agents (cure/phosphate are excluded).
-- Residual bands in data/sausage_ingredients_p5.csv are synthetic benchmark assumptions for the
-- non-measured mass complement (NaCl counted separately as salt). Case C5 is a declared
-- uncertainty stress case, not a validated supplier claim.
import RobustFormulation.OperationalMargins
import RobustFormulation.Phase4Witnesses

namespace RobustFormulation.Phase5Witnesses
open RobustFormulation RobustFormulation.Witnesses RobustFormulation.Phase4Witnesses

set_option maxHeartbeats 16000000

/-- Slab ingredients from the Phase 5 CSV (order: beef, pork, water, SPI, salt, seasoning). -/
def ings5 : List SlabIngredientBox := [
  @@ings@@]

def noms5 : List Comp := [@@noms@@]
def yNom5 : Rat := @@ynom@@

/-- The Phase 5 COA boxes, costs and nominals are exactly the v1 ones; only residuals are new. -/
theorem ings5_boxes : ings5.map (·.ing) = Witnesses.ings := by decide +kernel
theorem noms5_eq : noms5 = Witnesses.noms := by decide +kernel

/-! ## Phase 5a: two-sided residual slab optimum (epsilon = 0) -/

/-- Slab robust optimum: $@@slab_float@@/kg raw batch. -/
def slabCert : PrimalDualCert := @@slab@@
/-- Slab nominal optimum (point boxes, Y = 0.90). -/
def slabNominalCert : PrimalDualCert := @@nominal@@

theorem slabA_robust_optimal : checkSlabRobustOptimal L ings5 slabCert = true := by decide +kernel
theorem slabA_nominal_optimal :
    checkSlabRobustOptimal (nominalLimits L yNom5) (nominalSlabIngs ings5 noms5) slabNominalCert = true := by
  decide +kernel

/-- Designated slab Price of Robustness: `L`, `ings5`, `noms5`, `yNom5` fixed; epsilon = 0. -/
def checkDesignatedSlabPoR (rob nom : PrimalDualCert) : Bool :=
  checkSlabPriceOfRobustness L ings5 noms5 yNom5 rob nom

theorem designated_slab_bindings : L = defaultFSISLimits ∧ yNom5 = @@ynom@@ := ⟨rfl, rfl⟩

theorem slabA_designated_por_certified :
    checkDesignatedSlabPoR slabCert slabNominalCert = true := by
  decide +kernel

theorem slabA_optimum : slabCert.primalObj = @@slab_obj@@ := by decide +kernel
theorem slabA_nominal_matches_v1 : slabNominalCert.primalObj = nominalCert.primalObj := by
  decide +kernel
/-- Slab Price of Robustness = $@@por_float@@/kg raw batch. -/
theorem slabA_price_of_robustness : slabCert.primalObj - slabNominalCert.primalObj = @@por@@ := by
  decide +kernel
/-- Phase 4 coupled optimum - Phase 5a slab optimum = $@@vs_coupled_float@@/kg raw batch. -/
theorem slabA_vs_coupled : coupledRobustCert.primalObj - slabCert.primalObj = @@vs_coupled@@ := by
  decide +kernel

theorem slabA_min_cost :
    ∀ x' : Vec, SlabEndpoints L (slabBlendOf ings5 x') →
      slabLpCost ings5 (Vec.ofList slabCert.primal) ≤ slabLpCost ings5 x' :=
  (checkSlabPriceOfRobustness_sound slabA_designated_por_certified).2.2.2.2.2.2.1

/-! ## Separation: slab-verified, Phase 4 coupled-indeterminate -/

def slabBlend : SlabBlend := slabBlendOf ings5 (Vec.ofList slabCert.primal)

theorem separation_slab_verified : evaluateFrozenSlabBenchmark slabBlend = .verified := by
  decide +kernel
theorem separation_coupled_indeterminate :
    evaluateFrozenCoupledBenchmark slabBlend.toBlend = .indeterminate := by
  decide +kernel
/-- On the Phase 4 coupled LP the slab optimum fails exactly rows @@p4_failed@@. -/
theorem separation_coupled_failed_rows :
    (List.range 22).filter (fun i => !decide ((buildCoupledRobustLP L ings).b i ≤
      mulVec (buildCoupledRobustLP L ings).A 6 (Vec.ofList slabCert.primal) i)) = @@p4_failed@@ := by
  decide +kernel

theorem slabBlend_compliant : SlabCompliant L slabBlend :=
  evaluateFrozenSlabBenchmark_verified_sound _ separation_slab_verified

/-! ## Case C rescue: `Witnesses.widened` with the Phase 5 residuals -/

/-- Attach the Phase 5 residual intervals (by position) to a list of COA boxes. -/
def withResiduals (xs : List IngredientBox) : List SlabIngredientBox :=
  List.zipWith (fun i s => ⟨i, s.residual⟩) xs ings5

def widened5 : List SlabIngredientBox := withResiduals widened

/-- Rescue optimum: $@@rescue_float@@/kg raw batch (beef protein floor 0.08 lifted to 0.128 by
    the residual closure f + w + p >= 0.988). -/
def rescueCert : PrimalDualCert := @@rescue@@

theorem caseC_rescue_optimal : checkSlabRobustOptimal L widened5 rescueCert = true := by
  decide +kernel
theorem caseC_rescue_optimum : rescueCert.primalObj = @@rescue_obj@@ := by decide +kernel
theorem caseC_rescue_verified :
    evaluateFrozenSlabBenchmark (slabBlendOf widened5 (Vec.ofList rescueCert.primal)) = .verified := by
  decide +kernel

/-! ## Case C5: beef moisture max @@c5_wmax@@ on top of Case C, still infeasible -/

def caseC5BeefMoistureMax : Rat := @@c5_wmax@@

def widenedC5 : List SlabIngredientBox :=
  widened5.map fun s =>
    if s.ing.name = "beef_80_20" then
      { s with ing := { s.ing with moisture := ⟨s.ing.moisture.lo, caseC5BeefMoistureMax⟩ } }
    else s

def caseC5Ray : FarkasCert := ⟨@@c5_ray@@⟩

theorem caseC5_ray_checks :
    checkFarkasIneq (buildSlabRobustLP L widenedC5).m (buildSlabRobustLP L widenedC5).n
      (buildSlabRobustLP L widenedC5).A (buildSlabRobustLP L widenedC5).b caseC5Ray = true := by
  decide +kernel
theorem caseC5_no_slab_blend : ∀ x : Vec, ¬ SlabEndpoints L (slabBlendOf widenedC5 x) :=
  slabRobustLP_farkas_sound caseC5_ray_checks
theorem caseC5_verdict :
    evaluateSlabWithFarkas L widenedC5 rescueCert.primal caseC5Ray = .infeasible := by
  decide +kernel

/-! ## Phase 5b-1: weighing tolerances (`defaultScale`) under `defaultFSISLimits` -/

/-- Scale-robust continuous optimum: $@@s1_float@@/kg raw batch. -/
def scaleCert : PrimalDualCert := @@s1@@

theorem scale1_optimal : checkScaleSlabOptimal L ings5 defaultScale scaleCert = true := by
  decide +kernel
theorem scale1_optimum : scaleCert.primalObj = @@s1_obj@@ := by decide +kernel

/-- 0.1 kg grid 100 kg batch sheet (kg): $@@b1_float@@/kg raw batch. -/
def batch1 : List Rat := @@b1@@

theorem batch1_verified : evaluatePlantBatch L ings5 defaultScale batch1 = .verified := by
  decide +kernel
theorem batch1_total : vsum 6 (Vec.ofList batch1) = 100 := by decide +kernel
theorem batch1_cost :
    vsum 6 (fun j => sRowOf (fun s => s.ing.costPerKg) ings5 j * Vec.ofList batch1 j) /
      vsum 6 (Vec.ofList batch1) = @@b1_cost@@ := by
  decide +kernel

/-- Every weighing within ±50 g (majors) / ±10 g (minors) of the sheet, every slab lot and every
    yield in [0.88, 0.92] is compliant with the modeled baseline limits `L`, with realized
    seasoning in [1.45%, 1.55%] (target fixed at 1.5%; spice mass does not certify curing
    agents). Slab lots use the synthetic residual bands of the Phase 5 CSV. -/
theorem batch1_sound :
    ∀ m : Vec, (∀ j < ings5.length, 0 ≤ m j ∧
        Vec.ofList batch1 j - defaultScale.batchMassKg * Vec.ofList defaultScale.taus j ≤ m j ∧
        m j ≤ Vec.ofList batch1 j + defaultScale.batchMassKg * Vec.ofList defaultScale.taus j) →
      SlabBandCompliant L defaultScale.seasoningBand
        (slabBlendOf ings5 (fun j => m j / vsum ings5.length m)) :=
  checkPlantBatch_sound (evaluatePlantBatch_verified_sound batch1_verified)

/-! ## Phase 5b-2: guardbands (`defaultMargins`) + weighing tolerances -/

def Lg : FSISLimits := tightenLimits L defaultMargins

/-- Guardbanded scale-robust continuous optimum: $@@s2_float@@/kg raw batch. -/
def guardCert : PrimalDualCert := @@s2@@

theorem scale2_optimal : checkScaleSlabOptimal Lg ings5 defaultScale guardCert = true := by
  decide +kernel
theorem scale2_optimum : guardCert.primalObj = @@s2_obj@@ := by decide +kernel

/-- 0.1 kg grid guardbanded 100 kg batch sheet (kg): $@@b2_float@@/kg raw batch. -/
def batch2 : List Rat := @@b2@@

theorem batch2_verified : evaluatePlantBatch Lg ings5 defaultScale batch2 = .verified := by
  decide +kernel
theorem batch2_total : vsum 6 (Vec.ofList batch2) = 100 := by decide +kernel
theorem batch2_cost :
    vsum 6 (fun j => sRowOf (fun s => s.ing.costPerKg) ings5 j * Vec.ofList batch2 j) /
      vsum 6 (Vec.ofList batch2) = @@b2_cost@@ := by
  decide +kernel
/-- Still below the v1 independent-box optimum. -/
theorem batch2_below_v1_box :
    vsum 6 (fun j => sRowOf (fun s => s.ing.costPerKg) ings5 j * Vec.ofList batch2 j) /
      vsum 6 (Vec.ofList batch2) < robustCert.primalObj := by
  decide +kernel

/-- The guardbanded sheet is compliant under the modeled baseline limits L (encoded 9 CFR
    319.180 / 318.22 / 424.21 limits plus house specs, under moisture-only cook shrink and
    SPEC.md §5/§8 exclusions), for every weighing in tolerance, every slab lot and every yield
    in [0.88, 0.92] (margin monotonicity). Realized seasoning stays in [1.45%, 1.55%] around the
    fixed 1.5% target; spice mass does not certify curing agents. -/
theorem batch2_statutory_sound :
    ∀ m : Vec, (∀ j < ings5.length, 0 ≤ m j ∧
        Vec.ofList batch2 j - defaultScale.batchMassKg * Vec.ofList defaultScale.taus j ≤ m j ∧
        m j ≤ Vec.ofList batch2 j + defaultScale.batchMassKg * Vec.ofList defaultScale.taus j) →
      SlabBandCompliant L defaultScale.seasoningBand
        (slabBlendOf ings5 (fun j => m j / vsum ings5.length m)) := fun m hm =>
  tightenLimits_monotone_band defaultMargins_nonneg
    (checkPlantBatch_sound (evaluatePlantBatch_verified_sound batch2_verified) m hm)

end RobustFormulation.Phase5Witnesses
"""


# ---------------------------------------------------------------------------
# Phase 6: FDA dairy standardization, 21 CFR 131.110 (SPEC.md §9)
# ---------------------------------------------------------------------------

DAIRY_CSV = Path("data/dairy_streams.csv")
DAIRY_FIELDS = ("fat", "msnf", "water")
DAIRY_HEADERS = ("stream", "role", *(f"{f}_{k}" for f in DAIRY_FIELDS for k in ("nom", "min", "max")),
                 "cost_per_kg")
#: CSV role spelling -> Lean `DairyRole` constructor (read-only, P6-G01).
DAIRY_ROLES = MappingProxyType({"raw_milk": "rawMilk", "skim_milk": "skimMilk", "cream": "cream",
                                "condensed_skim": "condensedSkim", "dry_whole_milk": "dryWholeMilk",
                                "nfdm": "nfdm", "added_water": "addedWater"})
#: Canonical designated meter assignment (Lean `canonicalDairyRoles`).
CANONICAL_DAIRY_ROLES = ("raw_milk", "skim_milk", "cream", "condensed_skim", "nfdm")
#: Dry-powder roles with the 21 CFR 131.125(a) moisture ceiling (Lean `checkDairyRolePlausible`).
DRY_POWDER_ROLES = ("nfdm", "dry_whole_milk")
#: Lean `Char.isWhitespace`: what `dairyTrimName` strips.
DAIRY_WS = " \t\r\n"
DAIRY_M = 10


@dataclass(frozen=True)
class DairyStream:
    """Mirror of Lean `DairyStream` plus the CSV nominal composition."""

    name: str
    role: str  # CSV role spelling
    fat: tuple[Fraction, Fraction]
    msnf: tuple[Fraction, Fraction]
    water: tuple[Fraction, Fraction]
    cost: Fraction
    nominal: tuple[Fraction, Fraction, Fraction]


@dataclass(frozen=True)
class DairyLimits:
    """Mirror of Lean `DairyLimits`."""

    min_fat: Fraction
    max_fat: Fraction
    min_msnf: Fraction
    min_ts: Fraction
    max_ts: Fraction
    min_raw: Fraction
    max_nfdm: Fraction


#: 21 CFR 131.110(a) floors (min_fat, min_msnf) plus house specs (max_fat, TS band, raw-milk
#: floor, NFDM ceiling). Mirror of Lean `defaultDairyLimits`.
DEFAULT_DAIRY_LIMITS = DairyLimits(Fraction(13, 400), Fraction(3, 80), Fraction(33, 400),
                                   Fraction(3, 25), Fraction(129, 1000), Fraction(1, 2),
                                   Fraction(3, 100))
#: Immutable canonical profiles (P6-03, P6-G01): tuples and read-only mappings.
DEFAULT_DAIRY_TAUS = (Fraction(1, 1000), Fraction(1, 1000), Fraction(2, 10000),
                      Fraction(2, 10000), Fraction(0))
DEFAULT_DAIRY_BATCH = Fraction(10000)
#: Phase 6 designated 10,000 kg silo sheet on the 1 kg grid (SPEC.md §9.4).
SILO_SHEET = tuple(Fraction(v) for v in (9387, 582, 5, 26, 0))
#: Tight total-solids ceiling for the box-vs-slab feasibility separation.
TIGHT_MAX_TS = Fraction(16, 125)
#: Case C: raw milk, skim, cream only, with MSNF floor 9%.
CASE_C_DAIRY_MIN_MSNF = Fraction(9, 100)
#: Case D: cream + NFDM + added water (21 CFR 131.110(a) adulteration).
CASE_D_DAIRY = (Fraction(0), Fraction(0), Fraction(85, 1000), Fraction(0), Fraction(88, 1000),
                Fraction(827, 1000))
ADDED_WATER = DairyStream("added_water", "added_water", (Fraction(0), Fraction(0)),
                          (Fraction(0), Fraction(0)), (Fraction(1), Fraction(1)), Fraction(0),
                          (Fraction(0), Fraction(0), Fraction(1)))

#: Frozen benchmark streams (Lean `Phase6Witnesses.streams5`), snapshot of data/dairy_streams.csv;
#: `check_frozen_dairy_silo_sheet` accepts only these (P6-01 Tier 3).
FROZEN_DAIRY_STREAMS = (
    DairyStream("raw_milk", "raw_milk", (Fraction(69, 2000), Fraction(79, 2000)),
                    (Fraction(21, 250), Fraction(89, 1000)), (Fraction(1749, 2000), Fraction(1757, 2000)), Fraction(12, 25),
                    (Fraction(37, 1000), Fraction(173, 2000), Fraction(1753, 2000))),
    DairyStream("raw_skim", "skim_milk", (Fraction(1, 2000), Fraction(3, 2000)),
                    (Fraction(171, 2000), Fraction(181, 2000)), (Fraction(1819, 2000), Fraction(73, 80)), Fraction(6, 25),
                    (Fraction(1, 1000), Fraction(11, 125), Fraction(911, 1000))),
    DairyStream("cream_40", "cream", (Fraction(39, 100), Fraction(41, 100)),
                    (Fraction(51, 1000), Fraction(57, 1000)), (Fraction(269, 500), Fraction(277, 500)), Fraction(16, 5),
                    (Fraction(2, 5), Fraction(27, 500), Fraction(273, 500))),
    DairyStream("condensed_skim", "condensed_skim", (Fraction(1, 1000), Fraction(3, 1000)),
                    (Fraction(73, 250), Fraction(77, 250)), (Fraction(691, 1000), Fraction(141, 200)), Fraction(23, 25),
                    (Fraction(1, 500), Fraction(3, 10), Fraction(349, 500))),
    DairyStream("nfdm", "nfdm", (Fraction(3, 500), Fraction(1, 100)),
                    (Fraction(19, 20), Fraction(241, 250)), (Fraction(3, 100), Fraction(1, 25)), Fraction(17, 5),
                    (Fraction(1, 125), Fraction(957, 1000), Fraction(7, 200))),
)


def validate_dairy_csv(csv_path: Path) -> list[dict[str, str]]:
    """Dairy CSV contract: exact header columns, unique stream names, known roles,
    0 <= min <= nom <= max <= 1 per component, cost >= 0, exact three-part nominal closure
    (fat_nom + msnf_nom + water_nom == 1) and a non-empty equality slab
    (sum(min) <= 1 <= sum(max)). Exact closure is the synthetic-benchmark contract; independent
    lab assays need a declared reconciliation convention (see validate_p5_csv).

    Every number is converted to an exact `Fraction` before any comparison or sum, so the result
    never depends on the ambient `decimal` context precision (P6-04, P6-G02). Stream names must
    be non-empty, unpadded, free of quotes, backslashes and control characters, and distinct
    after Unicode NFC normalization (P6-07)."""
    if not csv_path.exists():
        raise FileNotFoundError(f"Dairy CSV not found: {csv_path}")
    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        header = next(csv.reader(handle), None)
    if not header:
        raise ValueError(f"Dairy CSV has no header row: {csv_path}")
    names = [h.strip() for h in header]
    if names != header or len(set(names)) != len(names) or any(not h for h in names):
        raise ValueError(f"Dairy CSV header has blank, duplicate or padded columns: {csv_path}")
    missing = [h for h in DAIRY_HEADERS if h not in names]
    if missing:
        raise ValueError(f"Dairy CSV header is missing column(s) {missing}: {csv_path}")
    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    errors, seen = [], {}
    if not rows:
        errors.append("no stream rows")
    for idx, row in enumerate(rows, start=2):
        raw_name = row.get("stream") or ""
        name = raw_name.strip()
        key = unicodedata.normalize("NFC", name)
        if not name:
            errors.append(f"Row {idx}: empty stream name")
        elif raw_name != name:
            errors.append(f"Row {idx} ({name!r}): leading or trailing whitespace in stream name")
        elif any(ch in '"\\' or ord(ch) < 32 or ord(ch) == 127 for ch in name):
            errors.append(f"Row {idx} ({name!r}): quote, backslash or control character in name")
        elif key in seen:
            errors.append(f"Row {idx} ({name!r}): duplicate stream name (first on row {seen[key]})")
        else:
            seen[key] = idx
        if (row.get("role") or "").strip() not in DAIRY_ROLES:
            errors.append(f"Row {idx} ({name}): unknown role {row.get('role')!r}")
        try:
            vals = {f: tuple(Fraction(parse_decimal(row.get(f"{f}_{k}")))
                             for k in ("min", "nom", "max"))
                    for f in DAIRY_FIELDS}
            cost = Fraction(parse_decimal(row.get("cost_per_kg")))
        except ValueError as exc:
            errors.append(f"Row {idx} ({name}): {exc}")
            continue
        for f, (lo, nom, hi) in vals.items():
            if not (0 <= lo <= nom <= hi <= 1):
                errors.append(f"Row {idx} ({name}) {f}: invalid bounds [{lo}, {nom}, {hi}]")
        if cost < 0:
            errors.append(f"Row {idx} ({name}): negative cost")
        if sum((v[1] for v in vals.values()), Fraction(0)) != 1:
            errors.append(f"Row {idx} ({name}): nominal fat + msnf + water != 1")
        if not (sum((v[0] for v in vals.values()), Fraction(0)) <= 1
                <= sum((v[2] for v in vals.values()), Fraction(0))):
            errors.append(f"Row {idx} ({name}): empty equality slab")
    if errors:
        raise ValueError("Dairy CSV validation failed:\n  " + "\n  ".join(errors))
    return rows


def load_dairy_streams(csv_path: Path) -> list[DairyStream]:
    out = []
    for r in validate_dairy_csv(csv_path):
        def iv(f):
            return (Fraction(parse_decimal(r[f"{f}_min"])), Fraction(parse_decimal(r[f"{f}_max"])))
        out.append(DairyStream(r["stream"], r["role"].strip(), iv("fat"), iv("msnf"),
                               iv("water"), Fraction(parse_decimal(r["cost_per_kg"])),
                               tuple(Fraction(parse_decimal(r[f"{f}_nom"])) for f in DAIRY_FIELDS)))
    return out


def dairy_box(s: DairyStream):
    return ([s.fat[0], s.msnf[0], s.water[0]], [s.fat[1], s.msnf[1], s.water[1]])


DAIRY_K = MappingProxyType({"fat": (Fraction(1), Fraction(0), Fraction(0)),
                            "msnf": (Fraction(0), Fraction(1), Fraction(0)),
                            "ts": (Fraction(1), Fraction(1), Fraction(0))})


def d_slab_upper(k, s: DairyStream) -> Fraction:
    lo, hi = dairy_box(s)
    return slab_upper_vec(k, lo, hi, Fraction(1), Fraction(1))


def d_slab_lower(k, s: DairyStream) -> Fraction:
    return -d_slab_upper([-v for v in k], s)


def d_box_upper(k, s: DairyStream) -> Fraction:
    lo, hi = dairy_box(s)
    return box_upper(k, lo, hi)


def d_box_lower(k, s: DairyStream) -> Fraction:
    return -d_box_upper([-v for v in k], s)


def dairy_limits_valid(lim: DairyLimits) -> bool:
    """Lean `checkDairyLimitsValid`."""
    vals = (lim.min_fat, lim.max_fat, lim.min_msnf, lim.min_ts, lim.max_ts, lim.min_raw,
            lim.max_nfdm)
    return (all(0 <= Fraction(v) <= 1 for v in vals) and lim.min_fat <= lim.max_fat
            and lim.min_ts <= lim.max_ts)


def dairy_trim(name: str) -> str:
    """Lean `dairyTrimName`: strip `Char.isWhitespace` (space, tab, CR, LF) at both ends."""
    return name.strip(DAIRY_WS)


def dairy_role_plausible(s: DairyStream) -> bool:
    """Lean `checkDairyRolePlausible`: dry powders hold at most 5% moisture (21 CFR 131.125(a))."""
    return s.role not in DRY_POWDER_ROLES or Fraction(s.water[1]) <= Fraction(1, 20)


def dairy_line_valid(s: DairyStream) -> bool:
    """Lean `checkDairyLineValid` (weight sign is checked on the blend). A role outside
    `DAIRY_ROLES` has no Lean constructor and is rejected first (P6-02a)."""
    if not isinstance(s.role, str) or s.role not in DAIRY_ROLES:
        return False
    lo, hi = dairy_box(s)
    return (bool(dairy_trim(s.name)) and dairy_role_plausible(s) and s.cost >= 0
            and all(unit_interval(iv) for iv in (s.fat, s.msnf, s.water))
            and sum(lo) <= 1 <= sum(hi))


def dairy_duplicates_consistent(ss) -> bool:
    """Lean `checkDairyDuplicatesConsistent`, on trimmed names (P6-07)."""
    def meta(s):
        return (s.role, s.fat, s.msnf, s.water, s.cost)
    return all(dairy_trim(a.name) != dairy_trim(b.name) or meta(a) == meta(b)
               for a in ss for b in ss)


def dairy_scale_valid(ss: list[DairyStream], taus, batch) -> bool:
    """Lean `checkDairyScaleValid`; strict length so `zip` never truncates."""
    taus = [Fraction(t) for t in taus]
    return (len(taus) == len(ss) and Fraction(batch) > 0 and all(t >= 0 for t in taus)
            and sum(taus, Fraction(0)) < 1)


def dairy_rows(lim: DairyLimits, ss: list[DairyStream], box: bool = False):
    """Exact mirror of Lean `dairyRow` / `dairyBoxRow` (10 rows)."""
    up, lo = (d_box_upper, d_box_lower) if box else (d_slab_upper, d_slab_lower)

    def ind(role):
        return [Fraction(1) if s.role == role else Fraction(0) for s in ss]
    K = DAIRY_K
    return [([Fraction(1)] * len(ss), Fraction(1)), ([Fraction(-1)] * len(ss), Fraction(-1)),
            ([-v for v in ind("added_water")], Fraction(0)), (ind("raw_milk"), lim.min_raw),
            ([-v for v in ind("nfdm")], -lim.max_nfdm),
            ([lo(K["fat"], s) for s in ss], lim.min_fat),
            ([-up(K["fat"], s) for s in ss], -lim.max_fat),
            ([lo(K["msnf"], s) for s in ss], lim.min_msnf),
            ([lo(K["ts"], s) for s in ss], lim.min_ts),
            ([-up(K["ts"], s) for s in ss], -lim.max_ts)]


def require_dairy_streams(lim: DairyLimits, ss: list[DairyStream]) -> None:
    if not dairy_limits_valid(lim):
        raise ValueError("invalid dairy limits")
    if not all(dairy_line_valid(s) for s in ss):
        raise ValueError("invalid dairy stream (bounds, cost or empty equality slab)")
    if not dairy_duplicates_consistent(ss):
        raise ValueError("duplicate stream names with inconsistent metadata")


def build_dairy_lp(lim: DairyLimits, ss: list[DairyStream], box: bool = False) -> LP:
    require_dairy_streams(lim, ss)
    rows = dairy_rows(lim, ss, box)
    return LP([r[0] for r in rows], [r[1] for r in rows], [s.cost for s in ss])


def nominal_dairy(s: DairyStream) -> DairyStream:
    f, m, w = s.nominal
    return replace(s, fat=(f, f), msnf=(m, m), water=(w, w))


def build_dairy_scale_lp(lim: DairyLimits, ss: list[DairyStream], taus) -> LP:
    """Mirror of Lean `buildDairyScaleLP`: rows 0-1 unshifted, rows 2-9 shifted by
    sum |a_j - rhs| tau_j. Raises ValueError on inputs `checkDairyScaleOptimal` rejects."""
    require_dairy_streams(lim, ss)
    ss = list(ss)
    taus = [Fraction(t) for t in taus]
    if len(taus) != len(ss):
        raise ValueError(f"len(taus) = {len(taus)} != len(streams) = {len(ss)}")
    if any(t < 0 for t in taus) or sum(taus, Fraction(0)) >= 1:
        raise ValueError("tolerances must be non-negative with sum < 1")
    out = []
    for i, (a, rhs) in enumerate(dairy_rows(lim, ss)):
        shift = Fraction(0) if i in (0, 1) else sum((qabs(aj - rhs) * t for aj, t in zip(a, taus)),
                                                    Fraction(0))
        out.append((a, rhs + shift))
    return LP([r[0] for r in out], [r[1] for r in out], [s.cost for s in ss])


def dairy_batch_inputs_valid(lim: DairyLimits, ss: list[DairyStream], masses, taus, batch) -> bool:
    """Lean `checkDairyBatchInputsValid` plus the `0 < sum(M - B tau)` guard of `checkDairyBatch`.
    Copies its inputs; caller lists and tuples are never mutated."""
    ss, masses, taus = _seq(ss, "streams"), _seq(masses, "masses"), _seq(taus, "taus")
    masses, taus = [Fraction(m) for m in masses], [Fraction(t) for t in taus]
    if len(masses) != len(ss) or len(taus) != len(ss):
        return False
    return (dairy_limits_valid(lim) and all(dairy_line_valid(s) for s in ss)
            and dairy_duplicates_consistent(ss) and dairy_scale_valid(ss, taus, batch)
            and all(m >= 0 for m in masses) and sum(masses, Fraction(0)) == Fraction(batch)
            and sum((m - Fraction(batch) * t for m, t in zip(masses, taus)), Fraction(0)) > 0)


def dairy_batch_failures(lim: DairyLimits, ss: list[DairyStream], masses, taus=None,
                         batch=DEFAULT_DAIRY_BATCH) -> list[int]:
    """Mirror of Lean `checkDairyBatchRows`. Raises ValueError on malformed inputs."""
    taus = DEFAULT_DAIRY_TAUS if taus is None else taus
    ss, masses, taus = _seq(ss, "streams"), _seq(masses, "masses"), _seq(taus, "taus")
    if not dairy_batch_inputs_valid(lim, ss, masses, taus, batch):
        raise ValueError("malformed dairy batch inputs (see checkDairyBatchInputsValid)")
    ss = list(ss)
    masses = [Fraction(m) for m in masses]
    taus = [Fraction(t) for t in taus]
    batch = Fraction(batch)
    return [i for i, (a, rhs) in enumerate(dairy_rows(lim, ss)) if i not in (0, 1) and
            sum((lower_term(aj - rhs, m - batch * t, m + batch * t)
                 for aj, m, t in zip(a, masses, taus)), Fraction(0)) < 0]


def check_dairy_batch(lim: DairyLimits, ss: list[DairyStream], masses, taus=None,
                      batch=DEFAULT_DAIRY_BATCH) -> bool:
    """Mirror of Lean `checkDairyBatch`."""
    taus = DEFAULT_DAIRY_TAUS if taus is None else taus
    ss, masses, taus = _seq(ss, "streams"), _seq(masses, "masses"), _seq(taus, "taus")
    if not dairy_batch_inputs_valid(lim, ss, masses, taus, batch):
        return False
    return not dairy_batch_failures(lim, ss, masses, taus, batch)


def dairy_names_trimmed_distinct(ss) -> bool:
    """Lean `checkDairyNamesTrimmedDistinct`."""
    ns = [dairy_trim(s.name) for s in ss]
    return all(ns) and len(set(ns)) == len(ns)


def check_designated_dairy_batch(lim: DairyLimits, ss: list[DairyStream], masses, taus=None,
                                 batch=DEFAULT_DAIRY_BATCH) -> bool:
    """Mirror of Lean `checkDesignatedDairyBatch` (P6-01, P6-05a): `DEFAULT_DAIRY_LIMITS`,
    10,000 kg with `DEFAULT_DAIRY_TAUS`, canonical role order, distinct non-blank trimmed names,
    1 kg grid, closed NFDM chute (`masses[4] == 0`), and `check_dairy_batch`."""
    taus = DEFAULT_DAIRY_TAUS if taus is None else taus
    ss, masses, taus = _seq(ss, "streams"), _seq(masses, "masses"), _seq(taus, "taus")
    ss, masses, taus = list(ss), [Fraction(m) for m in masses], tuple(Fraction(t) for t in taus)
    return (lim == DEFAULT_DAIRY_LIMITS and Fraction(batch) == DEFAULT_DAIRY_BATCH
            and taus == DEFAULT_DAIRY_TAUS
            and tuple(s.role for s in ss) == CANONICAL_DAIRY_ROLES
            and dairy_names_trimmed_distinct(ss)
            and all(m.denominator == 1 for m in masses)
            and len(masses) == 5 and masses[4] == 0
            and check_dairy_batch(lim, ss, masses, taus, batch))


def check_frozen_dairy_silo_sheet(ss, masses) -> bool:
    """Mirror of Lean `checkFrozenDairySiloSheet` (P6-01 Tier 3): the streams must be exactly the
    frozen benchmark `FROZEN_DAIRY_STREAMS` (Lean `streams5`), then the designated check."""
    ss, masses = _seq(ss, "streams"), _seq(masses, "masses")
    return (tuple(ss) == FROZEN_DAIRY_STREAMS and len(masses) == 5
            and check_designated_dairy_batch(DEFAULT_DAIRY_LIMITS, ss, masses))


def fat_min_lot(s: DairyStream) -> tuple[Fraction, Fraction, Fraction]:
    """A mass-closed lot at the slab minimum of milkfat (Case B adversary)."""
    f = max(s.fat[0], 1 - s.msnf[1] - s.water[1])
    m = min(s.msnf[1], 1 - f - s.water[0])
    return (f, m, 1 - f - m)


def lean_str(text: str) -> str:
    """Lossless Lean string literal (P6-07): escapes backslash, quote, \\n \\r \\t, other
    control characters and DEL..U+00FF as \\xHH, U+0100..U+FFFF as \\uHHHH."""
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


def lean_dairy(s: DairyStream) -> str:
    return (f"⟨{lean_str(s.name)}, .{DAIRY_ROLES[s.role]}, ⟨{q(s.fat[0])}, {q(s.fat[1])}⟩, "
            f"⟨{q(s.msnf[0])}, {q(s.msnf[1])}⟩, ⟨{q(s.water[0])}, {q(s.water[1])}⟩, {q(s.cost)}⟩")


def lean_dcomp(c) -> str:
    return f"⟨{q(c[0])}, {q(c[1])}, {q(c[2])}⟩"


def render_phase6(csv_path: Path) -> tuple:
    lim = DEFAULT_DAIRY_LIMITS
    ss = load_dairy_streams(csv_path)
    nom = solve_exact(build_dairy_lp(lim, [nominal_dairy(s) for s in ss]))
    boxc = solve_exact(build_dairy_lp(lim, ss, box=True))
    slab = solve_exact(build_dairy_lp(lim, ss))
    box_lp = build_dairy_lp(lim, ss, box=True)
    box_lhs = mat_vec(box_lp.A, slab.x)
    box_failed = [i for i in range(DAIRY_M) if box_lhs[i] < box_lp.b[i]]
    tight = replace(lim, max_ts=TIGHT_MAX_TS)
    tight_box = build_dairy_lp(tight, ss, box=True)
    if highs(tight_box).status != 2:
        raise ValueError("tight-TS box LP is not infeasible")
    tight_ray = farkas_ray(tight_box)
    tight_slab = build_dairy_lp(tight, ss)
    tight_slab_ok = all(v >= b for v, b in zip(mat_vec(tight_slab.A, slab.x), tight_slab.b))
    scale = solve_exact(build_dairy_scale_lp(lim, ss, DEFAULT_DAIRY_TAUS))
    exact_domain = all(x >= t for x, t in zip(scale.x, DEFAULT_DAIRY_TAUS))
    # Fail closed: the template states this claim as a kernel theorem (`decide +kernel`), so a
    # custom CSV that breaks it must stop here, before any output is written.
    if not exact_domain:
        raise ValueError("dairy scale optimum is outside the exact weighing domain "
                         "(scale_exact_domain would not check)")
    if not check_designated_dairy_batch(lim, ss, SILO_SHEET):
        raise ValueError("designated silo sheet fails")
    silo_cost = dot([s.cost for s in ss], SILO_SHEET) / sum(SILO_SHEET)
    lot_b = [fat_min_lot(s) for s in ss]
    case_b_fat = dot(nom.x, [c[0] for c in lot_b])
    c3 = ss[:3]
    lim_c = replace(lim, min_msnf=CASE_C_DAIRY_MIN_MSNF)
    c_lp = build_dairy_lp(lim_c, c3)
    if highs(c_lp).status != 2:
        raise ValueError("dairy Case C is not infeasible")
    c_ray = farkas_ray(c_lp)
    ss6 = list(ss) + [ADDED_WATER]
    d_lp = build_dairy_lp(lim, ss6)
    d_lhs = mat_vec(d_lp.A, CASE_D_DAIRY)
    case_d_failed = [i for i in range(DAIRY_M) if d_lhs[i] < d_lp.b[i]]

    def f6(v):
        return f"{float(v):.6f}"
    tok = {
        "streams": ",\n  ".join(lean_dairy(s) for s in ss),
        "noms": ", ".join(lean_dcomp(s.nominal) for s in ss),
        "nominal": lean_cert(nom), "nominal_obj": q(nom.obj), "nominal_float": f6(nom.obj),
        "box": lean_cert(boxc), "box_obj": q(boxc.obj), "box_float": f6(boxc.obj),
        "slab": lean_cert(slab), "slab_obj": q(slab.obj), "slab_float": f6(slab.obj),
        "box_por": q(boxc.obj - nom.obj), "box_por_float": f6(boxc.obj - nom.obj),
        "slab_por": q(slab.obj - nom.obj), "slab_por_float": f6(slab.obj - nom.obj),
        "saving": q(boxc.obj - slab.obj), "saving_float": f6(boxc.obj - slab.obj),
        "box_failed": "[" + ", ".join(str(i) for i in box_failed) + "]",
        "tight_ts": q(TIGHT_MAX_TS), "tight_ray": qlist(tight_ray),
        "scale": lean_cert(scale), "scale_obj": q(scale.obj), "scale_float": f6(scale.obj),
        "silo": qlist(SILO_SHEET), "silo_cost": q(silo_cost), "silo_float": f6(silo_cost),
        "lot_b": ", ".join(lean_dcomp(c) for c in lot_b), "case_b": q(case_b_fat),
        "case_b_float": f"{float(case_b_fat) * 100:.4f}",
        "c_msnf": q(CASE_C_DAIRY_MIN_MSNF), "c_ray": qlist(c_ray),
        "case_d": qlist(CASE_D_DAIRY),
        "d_failed": "[" + ", ".join(str(i) for i in case_d_failed) + "]",
    }
    tok["provenance"] = csv_provenance(csv_path, "dairy_streams.csv",
                                       contract_ok=tuple(ss) == FROZEN_DAIRY_STREAMS,
                                       contract_name="FROZEN_DAIRY_STREAMS")
    template = LEAN_TEMPLATE_P6
    if not (tuple(ss) == FROZEN_DAIRY_STREAMS):
        template = option_a_template(LEAN_TEMPLATE_P6, "streams5", "List DairyStream", "FROZEN_DAIRY_STREAMS")
        tok["canonical_rows"] = ",\n  ".join(lean_dairy(s) for s in FROZEN_DAIRY_STREAMS)
    text = _fill_template(template, tok)
    return text, {"nominal_obj": nom.obj, "box_obj": boxc.obj, "slab_obj": slab.obj,
            "slab_x": slab.x, "box_por": boxc.obj - nom.obj, "slab_por": slab.obj - nom.obj,
            "saving": boxc.obj - slab.obj, "box_failed_rows": box_failed,
            "tight_ray": tight_ray, "tight_slab_ok": tight_slab_ok, "scale_obj": scale.obj,
            "scale_x": scale.x, "exact_domain": exact_domain, "silo_cost": silo_cost,
            "case_b_fat": case_b_fat, "case_c_ray": c_ray, "case_d_failed_rows": case_d_failed}


LEAN_TEMPLATE_P6 = """-- GENERATED by python/solve_and_emit.py --emit-phase6 from @@provenance@@.
-- Do not edit by hand. Phase 6 (SPEC.md §9): fluid milk standardized under 21 CFR 131.110 on the
-- untouched SlabCore. Every stream lot is mass-closed, fat + msnf + water = 1, inside its COA box.
-- `Ldairy` is the modeled baseline: the 131.110(a) floors (milkfat >= 3.25%, MSNF >= 8.25%, no
-- added water) plus house specs (milkfat <= 3.75%, total solids 12.00-12.90%, raw milk >= 50%,
-- NFDM <= 3%). Excluded: pasteurization, vitamins A/D (131.110(b)), characterizing flavors
-- (131.110(c)), AOAC methods (131.110(d)) and labeling (131.110(e)). COA intervals in
-- data/dairy_streams.csv are synthetic benchmark assumptions, not supplier claims. Trusted, not
-- proved: supplier stream identity and origin (131.110(a)), honest calibrated COA intervals, lab
-- assay variance (131.110(d)) and real flow-meter delivery versus the 1 kg setpoint grid.
-- HiGHS only chooses a basis; exact rational certificates are rebuilt in Python and re-checked
-- by the kernel. Units: USD per kg of standardized milk; silo sheets in kg.
import RobustFormulation.DairyStandardization

namespace RobustFormulation.Phase6Witnesses
open RobustFormulation

set_option maxHeartbeats 16000000

/-- Streams from the dairy CSV (order: raw milk, raw skim, 40% cream, condensed skim, NFDM). -/
def streams5 : List DairyStream := [
  @@streams@@]

def nomsDairy : List DairyComp := [@@noms@@]

/-- The designated limits. -/
def Ldairy : DairyLimits := defaultDairyLimits

/-! ## Price of Robustness: nominal, independent box, equality slab (epsilon = 0) -/

/-- Nominal optimum (point boxes): $@@nominal_float@@/kg. -/
def nominalCert : PrimalDualCert := @@nominal@@
/-- Independent-box optimum: $@@box_float@@/kg. -/
def boxCert : PrimalDualCert := @@box@@
/-- Equality-slab optimum: $@@slab_float@@/kg. -/
def slabCert : PrimalDualCert := @@slab@@

theorem dairy_nominal_optimal :
    checkDairySlabOptimal Ldairy (nominalDairyStreams streams5 nomsDairy) nominalCert = true := by
  decide +kernel
theorem dairy_box_optimal : checkDairyBoxOptimal Ldairy streams5 boxCert = true := by
  decide +kernel
theorem dairy_slab_optimal : checkDairySlabOptimal Ldairy streams5 slabCert = true := by
  decide +kernel

/-- Designated dairy Price of Robustness: `Ldairy`, `streams5`, `nomsDairy` fixed; epsilon = 0. -/
def checkDesignatedDairyPoR (rob nom : PrimalDualCert) : Bool :=
  checkDairySlabPoR Ldairy streams5 nomsDairy rob nom

theorem designated_dairy_bindings : Ldairy = defaultDairyLimits := rfl

theorem dairy_designated_por_certified :
    checkDesignatedDairyPoR slabCert nominalCert = true := by decide +kernel

theorem dairy_nominal_value : nominalCert.primalObj = @@nominal_obj@@ := by decide +kernel
theorem dairy_box_value : boxCert.primalObj = @@box_obj@@ := by decide +kernel
theorem dairy_slab_value : slabCert.primalObj = @@slab_obj@@ := by decide +kernel
/-- Box Price of Robustness = $@@box_por_float@@/kg. -/
theorem dairy_box_por : boxCert.primalObj - nominalCert.primalObj = @@box_por@@ := by
  decide +kernel
/-- Slab Price of Robustness = $@@slab_por_float@@/kg. -/
theorem dairy_slab_por : slabCert.primalObj - nominalCert.primalObj = @@slab_por@@ := by
  decide +kernel
/-- Box over-conservatism removed by mass closure = $@@saving_float@@/kg. -/
theorem dairy_box_saving : boxCert.primalObj - slabCert.primalObj = @@saving@@ := by
  decide +kernel

theorem dairy_slab_min_cost :
    ∀ x' : Vec, DairySlabEndpoints Ldairy (dairyBlendOf streams5 x') →
      dairyLpCost streams5 (Vec.ofList slabCert.primal) ≤ dairyLpCost streams5 x' :=
  (checkDairySlabPoR_sound dairy_designated_por_certified).2.2.2.2.2.1

/-! ## Separation: slab-verified, independent-box indeterminate -/

def slabBlend : DairyBlend := dairyBlendOf streams5 (Vec.ofList slabCert.primal)

theorem separation_slab_verified : evaluateFrozenDairyBenchmark slabBlend = .verified := by
  decide +kernel
theorem separation_box_indeterminate : evaluateDairyBox Ldairy slabBlend = .indeterminate := by
  decide +kernel
/-- On the independent-box LP the slab optimum fails exactly rows @@box_failed@@ (min total
    solids: the box lets fat, MSNF and water all sit low at once). -/
theorem separation_box_failed_rows :
    (List.range 10).filter (fun i => !decide ((buildDairyBoxLP Ldairy streams5).b i ≤
      mulVec (buildDairyBoxLP Ldairy streams5).A 5 (Vec.ofList slabCert.primal) i)) =
      @@box_failed@@ := by
  decide +kernel

theorem slabBlend_compliant : DairySlabCompliant Ldairy slabBlend :=
  evaluateFrozenDairyBenchmark_verified_sound _ separation_slab_verified

/-! ## Tight total solids: box infeasible, slab still verified -/

def LtightTS : DairyLimits := { Ldairy with maxTotalSolids := @@tight_ts@@ }
def tightBoxRay : FarkasCert := ⟨@@tight_ray@@⟩

theorem tightTS_box_ray_checks :
    checkFarkasIneq (buildDairyBoxLP LtightTS streams5).m (buildDairyBoxLP LtightTS streams5).n
      (buildDairyBoxLP LtightTS streams5).A (buildDairyBoxLP LtightTS streams5).b tightBoxRay
      = true := by
  decide +kernel
theorem tightTS_no_box_blend : ∀ x : Vec, ¬ DairyBoxEndpoints LtightTS (dairyBlendOf streams5 x) :=
  dairyBoxLP_farkas_sound tightTS_box_ray_checks
theorem tightTS_slab_verified : evaluateDairy LtightTS slabBlend = .verified := by decide +kernel

/-! ## Coriolis silo metering (`defaultDairyScale`) -/

/-- Metered continuous optimum: $@@scale_float@@/kg. -/
def scaleCert : PrimalDualCert := @@scale@@

theorem scale_optimal : checkDairyScaleOptimal Ldairy streams5 defaultDairyScale scaleCert = true := by
  decide +kernel
theorem scale_value : scaleCert.primalObj = @@scale_obj@@ := by decide +kernel
/-- Exact metering domain: `x j ≥ τ j` on all five streams (P5-03). -/
theorem scale_exact_domain :
    allLt 5 (fun j => decide (Vec.ofList defaultDairyScale.taus j ≤ Vec.ofList scaleCert.primal j))
      = true := by
  decide +kernel

/-- Designated 10,000 kg silo sheet on the 1 kg grid (kg): $@@silo_float@@/kg. -/
def siloSheet : List Rat := @@silo@@

theorem silo_verified :
    evaluateDesignatedDairyBatch Ldairy streams5 defaultDairyScale siloSheet = .verified := by
  decide +kernel
theorem silo_cost :
    vsum 5 (fun j => dRowOf (fun s => s.costPerKg) streams5 j * Vec.ofList siloSheet j) /
      vsum 5 (Vec.ofList siloSheet) = @@silo_cost@@ := by
  decide +kernel
theorem silo_exact_domain :
    allLt 5 (fun j => decide (defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j ≤
      Vec.ofList siloSheet j)) = true := by
  decide +kernel

/-- Every metering within ±10 kg (raw milk, skim) / ±2 kg (cream, condensed skim) / 0 kg (NFDM)
    of the sheet, with every mass-closed lot in its COA box, meets the modeled baseline. The
    worst-case milkfat margin is 0.5 g of fat in 10,000 kg (`650001/20000000` vs `13/400`), so
    delivery outside the declared box (for example 2 g less cream) can fail; meter calibration,
    density conversion and process variation are trusted, not modeled. This is the silo
    composition, not the finished packaged milk assayed under 21 CFR 131.110(a),(d). -/
theorem silo_sound :
    ∀ m : Vec, (∀ j < streams5.length, 0 ≤ m j ∧
        Vec.ofList siloSheet j - defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j ≤ m j ∧
        m j ≤ Vec.ofList siloSheet j + defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j) →
      DairySlabCompliant Ldairy (dairyBlendOf streams5 (fun j => m j / vsum streams5.length m)) :=
  (checkDesignatedDairyBatch_sound (evaluateDesignatedDairyBatch_verified_sound silo_verified)).2.2.2.2.2.2.2.2

/-! ## Frozen silo sheet (P6-01 Tier 3): bound to `Ldairy`, `streams5`, `defaultDairyScale` -/

/-- Only the frozen benchmark streams and limits, on the designated scale, the 1 kg grid and the
    closed NFDM chute; ingredient identity behind `streams5` remains a trusted input. -/
def checkFrozenDairySiloSheet (masses : List Rat) : Bool :=
  decide (masses.length = 5) && checkDesignatedDairyBatch Ldairy streams5 defaultDairyScale masses

def evaluateFrozenDairySiloSheet (masses : List Rat) : Verdict :=
  evaluateDesignatedDairyBatch Ldairy streams5 defaultDairyScale masses

theorem frozen_silo_verified : evaluateFrozenDairySiloSheet siloSheet = .verified := by
  decide +kernel

theorem checkFrozenDairySiloSheet_sound {masses : List Rat}
    (h : checkFrozenDairySiloSheet masses = true) :
    masses.length = 5 ∧ Vec.ofList masses 4 = 0 ∧ checkDairyOnGrid 1 masses = true ∧
    ∀ m : Vec, (∀ j < streams5.length, 0 ≤ m j ∧
        Vec.ofList masses j - defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j) →
      DairySlabCompliant Ldairy (dairyBlendOf streams5 (fun j => m j / vsum streams5.length m)) := by
  simp only [checkFrozenDairySiloSheet, Bool.and_eq_true, decide_eq_true_eq] at h
  have s := checkDesignatedDairyBatch_sound h.2
  exact ⟨h.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2⟩

theorem evaluateFrozenDairySiloSheet_verified_sound {masses : List Rat}
    (h : evaluateFrozenDairySiloSheet masses = .verified) : checkFrozenDairySiloSheet masses = true := by
  have hc := evaluateDesignatedDairyBatch_verified_sound h
  simp only [checkFrozenDairySiloSheet, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checkDesignatedDairyBatch_length hc, hc⟩

/-! ## Case B: the nominal optimum fails on an admissible seasonal lot -/

/-- Mass-closed lots at minimum milkfat in every COA box. -/
def caseBLot : List DairyComp := [@@lot_b@@]

theorem caseB_lot_admissible : checkNominalDairyInSlab streams5 caseBLot = true := by
  decide +kernel
/-- Milkfat of the nominal optimum on that lot: @@case_b_float@@% < 3.25%. -/
theorem caseB_fat :
    dRealSum dairyFatK (dairyBlendOf streams5 (Vec.ofList nominalCert.primal)) caseBLot =
      @@case_b@@ := by
  decide +kernel
theorem caseB_not_compliant :
    ¬ DairyCompliant Ldairy (dairyBlendOf streams5 (Vec.ofList nominalCert.primal)) caseBLot :=
  fun h => absurd h.2.2.2.2.2.1 (by rw [caseB_fat]; decide +kernel)

/-! ## Case C: raw milk, skim and cream cannot reach MSNF @@c_msnf@@ -/

def streams3 : List DairyStream := streams5.take 3
def LcaseC : DairyLimits := { Ldairy with minMSNF := @@c_msnf@@ }
def caseCRay : FarkasCert := ⟨@@c_ray@@⟩

theorem caseC_ray_checks :
    checkFarkasIneq (buildDairySlabLP LcaseC streams3).m (buildDairySlabLP LcaseC streams3).n
      (buildDairySlabLP LcaseC streams3).A (buildDairySlabLP LcaseC streams3).b caseCRay = true := by
  decide +kernel
theorem caseC_no_blend : ∀ x : Vec, ¬ DairySlabEndpoints LcaseC (dairyBlendOf streams3 x) :=
  dairySlabLP_farkas_sound caseC_ray_checks
theorem caseC_verdict : evaluateDairyWithFarkas LcaseC streams3 [1, 0, 0] caseCRay = .infeasible := by
  decide +kernel

/-! ## Case D: 21 CFR 131.110(a) added-water adulteration -/

def addedWaterStream : DairyStream := ⟨"added_water", .addedWater, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, 0⟩
def streams6 : List DairyStream := streams5 ++ [addedWaterStream]
/-- Cream + NFDM + added water (raw milk, skim, cream, condensed skim, NFDM, water). -/
def caseD : List Rat := @@case_d@@

theorem caseD_rejected :
    evaluateFrozenDairyBenchmark (dairyBlendOf streams6 (Vec.ofList caseD)) = .indeterminate := by
  decide +kernel
/-- Composition rows 5–9 all pass; rows 2 (added water), 3 (raw milk) and 4 (NFDM) each fail. -/
theorem caseD_failed_rows :
    (List.range 10).filter (fun i => !decide ((buildDairySlabLP Ldairy streams6).b i ≤
      mulVec (buildDairySlabLP Ldairy streams6).A 6 (Vec.ofList caseD) i)) = @@d_failed@@ := by
  decide +kernel
theorem caseD_not_compliant :
    ∀ r, ¬ DairyCompliant Ldairy (dairyBlendOf streams6 (Vec.ofList caseD)) r :=
  fun _ h => absurd h.2.2.1 (by decide +kernel)

end RobustFormulation.Phase6Witnesses
"""


# ---------------------------------------------------------------------------
# Phase 7: FDA CPG nutrition labeling, 21 CFR 101.9 / 101.12 / 101.54 / 101.61 (SPEC.md §10)
# ---------------------------------------------------------------------------

CPG_CSV = Path("data/cpg_bar_ingredients.csv")
#: The seven slab coordinates (Lean `CpgComp` order).
CPG_FIELDS = ("unsat_fat", "sat_fat", "protein", "avail_carb", "sol_fiber", "insol_fiber", "moisture")
CPG_ALL_FIELDS = CPG_FIELDS + ("residual", "sodium")
CPG_HEADERS = ("ingredient", "role",
               *(f"{f}_{k}" for f in CPG_ALL_FIELDS for k in ("nom", "min", "max")), "cost_per_kg")
#: CSV role spelling -> Lean `CpgRole` constructor (read-only).
CPG_ROLES = MappingProxyType({"grain_base": "grainBase", "soluble_fiber": "solubleFiber",
                              "insoluble_fiber": "insolubleFiber", "cocoa_flavor": "cocoaFlavor",
                              "nut_seed": "nutSeed", "binder_syrup": "binderSyrup", "salt": "salt"})
#: Canonical designated bin assignment (Lean `canonicalCpgRoles`).
CANONICAL_CPG_ROLES = ("grain_base", "soluble_fiber", "insoluble_fiber", "cocoa_flavor", "nut_seed",
                       "binder_syrup", "salt")
CPG_M = 20


@dataclass(frozen=True)
class CpgIngredient:
    """Mirror of Lean `CpgIngredient` plus the CSV nominal composition. Manual `__slots__`
    (Python 3.9 has no `slots=True`): no live `__dict__`, so `vars()` raises `TypeError`."""

    __slots__ = ("name", "role", "comp", "residual", "sodium", "cost", "nominal", "residual_nom",
                 "sodium_nom")
    name: str
    role: str  # CSV role spelling
    comp: tuple  # seven (lo, hi) intervals, CPG_FIELDS order
    residual: tuple[Fraction, Fraction]
    sodium: tuple[Fraction, Fraction]
    cost: Fraction
    nominal: tuple  # seven nominal fractions
    residual_nom: Fraction
    sodium_nom: Fraction


@dataclass(frozen=True)
class CpgLabel:
    """Mirror of Lean `CpgLabel` (serving g; kcal; g; g; g; g; mg). Manual `__slots__`."""

    __slots__ = ("serving", "calories", "total_fat", "sat_fat", "fiber", "protein", "sodium_mg")
    serving: Fraction
    calories: Fraction
    total_fat: Fraction
    sat_fat: Fraction
    fiber: Fraction
    protein: Fraction
    sodium_mg: Fraction


@dataclass(frozen=True)
class CpgLimits:
    """Mirror of Lean `CpgLimits`. Manual `__slots__`."""

    __slots__ = ("label", "min_grain", "max_insol", "min_cocoa", "min_nut", "min_binder", "min_salt",
                 "max_salt", "min_moisture", "max_moisture", "max_fat_claim_g", "min_high_fiber_g",
                 "max_low_sodium_mg")
    label: CpgLabel
    min_grain: Fraction
    max_insol: Fraction
    min_cocoa: Fraction
    min_nut: Fraction
    min_binder: Fraction
    min_salt: Fraction
    max_salt: Fraction
    min_moisture: Fraction
    max_moisture: Fraction
    max_fat_claim_g: Fraction
    min_high_fiber_g: Fraction
    max_low_sodium_mg: Fraction


#: One 40 g bar (RACC, 21 CFR 101.12): 120 kcal, 2.5 g fat, 1 g sat fat, 6 g fiber, 4 g protein,
#: 120 mg sodium. Mirror of Lean `defaultCpgLabel`.
DEFAULT_CPG_LABEL = CpgLabel(Fraction(40), Fraction(120), Fraction(5, 2), Fraction(1), Fraction(6),
                             Fraction(4), Fraction(120))
#: Mirror of Lean `defaultCpgLimits` (house role specs + 101.54/101.61 claim thresholds).
DEFAULT_CPG_LIMITS = CpgLimits(DEFAULT_CPG_LABEL, Fraction(2, 5), Fraction(2, 25), Fraction(1, 20),
                               Fraction(1, 50), Fraction(11, 50), Fraction(1, 200),
                               Fraction(7, 1000), Fraction(7, 100), Fraction(4, 25), Fraction(3),
                               Fraction(28, 5), Fraction(140))
#: 500 kg mixer: ±0.5 kg on bins 0-5, ±0.05 kg on the sea-salt micro-scale bin 6 (immutable).
DEFAULT_CPG_TAUS = (Fraction(1, 1000),) * 6 + (Fraction(1, 10000),)
DEFAULT_CPG_BATCH = Fraction(500)
#: Designated 500 kg batch sheet on the 0.1 kg grid (SPEC.md §10.4).
CPG_BATCH_SHEET = (Fraction(2903, 10), Fraction(173, 10), Fraction(393, 10), Fraction(289, 10),
                   Fraction(53, 5), Fraction(111), Fraction(13, 5))
#: Tight-calorie separation and Case C infeasible declarations (kcal per 40 g).
TIGHT_CPG_CALORIES = Fraction(110)
CASE_C_CPG_CALORIES = Fraction(100)
#: Case D blends: high fat + high salt, and disclosure-only high fat.
CASE_D_CPG = (
    (Fraction(50, 100), Fraction(6, 100), Fraction(8, 100), Fraction(5, 100), Fraction(8, 100),
     Fraction(22, 100), Fraction(1, 100)),
    (Fraction(503, 1000), Fraction(60, 1000), Fraction(80, 1000), Fraction(50, 1000),
     Fraction(80, 1000), Fraction(220, 1000), Fraction(7, 1000)),
)
#: Linear functionals on the seven coordinates (Lean `cpgTotalFatK` ...), read-only tuples.
CPG_K = MappingProxyType({
    "fat": (Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "sfat": (Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "prot": (Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "fib": (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(1), Fraction(0)),
    "mois": (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    "kcal": (Fraction(9), Fraction(9), Fraction(4), Fraction(4), Fraction(2), Fraction(0), Fraction(0)),
})

#: Frozen benchmark ingredients (Lean `Phase7Witnesses.bars7`), snapshot of
#: data/cpg_bar_ingredients.csv; `check_frozen_cpg_batch_sheet` accepts only these (Tier 3).
FROZEN_CPG_INGREDIENTS = (
    CpgIngredient("rolled_oats", "grain_base",
                  ((Fraction(21, 500), Fraction(8, 125)),
                   (Fraction(1, 125), Fraction(2, 125)),
                   (Fraction(14, 125), Fraction(21, 125)),
                   (Fraction(97, 200), Fraction(81, 125)),
                   (Fraction(3, 100), Fraction(13, 250)),
                   (Fraction(9, 200), Fraction(39, 500)),
                   (Fraction(17, 200), Fraction(29, 200))),
                  (Fraction(3, 200), Fraction(1, 40)), (Fraction(1, 20000), Fraction(1, 5000)), Fraction(8, 5),
                  (Fraction(53, 1000), Fraction(3, 250), Fraction(69, 500), Fraction(281, 500), Fraction(1, 25), Fraction(3, 50), Fraction(23, 200)),
                  Fraction(1, 50), Fraction(1, 10000)),
    CpgIngredient("chicory_inulin", "soluble_fiber",
                  ((Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(1, 25), Fraction(1, 8)),
                   (Fraction(81, 100), Fraction(91, 100)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(1, 40), Fraction(13, 200))),
                  (Fraction(1, 100), Fraction(1, 50)), (Fraction(1, 5000), Fraction(1, 1250)), Fraction(21, 5),
                  (Fraction(0), Fraction(0), Fraction(0), Fraction(2, 25), Fraction(43, 50), Fraction(0), Fraction(9, 200)),
                  Fraction(3, 200), Fraction(1, 2000)),
    CpgIngredient("oat_hull_fiber", "insoluble_fiber",
                  ((Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(1, 100), Fraction(4, 125)),
                   (Fraction(3, 200), Fraction(11, 200)),
                   (Fraction(1, 100), Fraction(4, 125)),
                   (Fraction(157, 200), Fraction(179, 200)),
                   (Fraction(1, 25), Fraction(9, 100))),
                  (Fraction(9, 500), Fraction(4, 125)), (Fraction(1, 5000), Fraction(7, 10000)), Fraction(31, 10),
                  (Fraction(0), Fraction(0), Fraction(1, 50), Fraction(3, 100), Fraction(1, 50), Fraction(21, 25), Fraction(13, 200)),
                  Fraction(1, 40), Fraction(1, 2500)),
    CpgIngredient("cocoa_powder", "cocoa_flavor",
                  ((Fraction(7, 200), Fraction(13, 200)),
                   (Fraction(7, 100), Fraction(11, 100)),
                   (Fraction(17, 100), Fraction(23, 100)),
                   (Fraction(7, 40), Fraction(11, 40)),
                   (Fraction(11, 200), Fraction(11, 125)),
                   (Fraction(9, 40), Fraction(61, 200)),
                   (Fraction(3, 100), Fraction(3, 50))),
                  (Fraction(9, 200), Fraction(13, 200)), (Fraction(1, 10000), Fraction(1, 2500)), Fraction(34, 5),
                  (Fraction(1, 20), Fraction(9, 100), Fraction(1, 5), Fraction(9, 40), Fraction(7, 100), Fraction(53, 200), Fraction(9, 200)),
                  Fraction(11, 200), Fraction(1, 5000)),
    CpgIngredient("almond_butter", "nut_seed",
                  ((Fraction(87, 200), Fraction(111, 200)),
                   (Fraction(17, 500), Fraction(29, 500)),
                   (Fraction(7, 40), Fraction(49, 200)),
                   (Fraction(11, 200), Fraction(1, 8)),
                   (Fraction(1, 100), Fraction(11, 500)),
                   (Fraction(13, 200), Fraction(21, 200)),
                   (Fraction(9, 500), Fraction(21, 500))),
                  (Fraction(3, 125), Fraction(9, 250)), (Fraction(1, 10000), Fraction(1, 2500)), Fraction(19, 2),
                  (Fraction(99, 200), Fraction(9, 200), Fraction(21, 100), Fraction(9, 100), Fraction(3, 200), Fraction(17, 200), Fraction(3, 100)),
                  Fraction(3, 100), Fraction(1, 5000)),
    CpgIngredient("brown_rice_syrup", "binder_syrup",
                  ((Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(1, 200), Fraction(1, 50)),
                   (Fraction(143, 200), Fraction(167, 200)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(31, 200), Fraction(51, 200))),
                  (Fraction(3, 500), Fraction(7, 500)), (Fraction(1, 2500), Fraction(3, 2500)), Fraction(21, 10),
                  (Fraction(0), Fraction(0), Fraction(1, 100), Fraction(31, 40), Fraction(0), Fraction(0), Fraction(41, 200)),
                  Fraction(1, 100), Fraction(1, 1250)),
    CpgIngredient("sea_salt", "salt",
                  ((Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(0), Fraction(0)),
                   (Fraction(1, 500), Fraction(1, 125))),
                  (Fraction(124, 125), Fraction(499, 500)), (Fraction(77, 200), Fraction(79, 200)), Fraction(4, 5),
                  (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 200)),
                  Fraction(199, 200), Fraction(39, 100)),
)

def validate_cpg_csv(csv_path: Path) -> list[dict[str, str]]:
    """CPG CSV contract: exact header columns, clean identifiers (non-empty, unpadded, no quotes,
    backslashes or control characters, distinct after NFC), known roles, and for all nine
    intervals 0 <= min <= nom <= max <= 1, cost >= 0, exact eight-part nominal closure
    (seven coordinates + residual_nom == 1), sodium inside the ash (sodium_max <= residual_min)
    and a non-empty slab (Lean `checkSlabBoxValid` with sumLo = 1 - residual_max,
    sumHi = 1 - residual_min). Every number becomes an exact `Fraction` before any comparison or
    sum, so the result never depends on the `decimal` context precision.

    Schema: exactly `CPG_HEADERS` plus an optional `notes` column; no surplus cells. Identifier
    boundary: this ingestion rejects every Unicode control/format character (`Cc`, `Cf`) and
    invisible or separator-only names and detects NFC duplicates, whereas Lean `cpgTrimName` only
    trims ASCII `Char.isWhitespace` (space, tab, CR, LF) so that it reduces in the kernel."""
    if not csv_path.exists():
        raise FileNotFoundError(f"CPG CSV not found: {csv_path}")
    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        header = next(csv.reader(handle), None)
    if not header:
        raise ValueError(f"CPG CSV has no header row: {csv_path}")
    names = [h.strip() for h in header]
    if names != header or len(set(names)) != len(names) or any(not h for h in names):
        raise ValueError(f"CPG CSV header has blank, duplicate or padded columns: {csv_path}")
    missing = [h for h in CPG_HEADERS if h not in names]
    if missing:
        raise ValueError(f"CPG CSV header is missing column(s) {missing}: {csv_path}")
    extra = [h for h in names if h not in CPG_HEADERS and h != "notes"]
    if extra:
        raise ValueError(f"CPG CSV header has unknown column(s) {extra}: {csv_path}")
    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    errors, seen = [], {}
    if not rows:
        errors.append("no ingredient rows")
    for idx, row in enumerate(rows, start=2):
        if None in row:
            errors.append(f"Row {idx}: surplus data cell(s) beyond the header")
            continue
        raw_name = row.get("ingredient") or ""
        name = raw_name.strip()
        key = unicodedata.normalize("NFC", name)
        if not name:
            errors.append(f"Row {idx}: empty ingredient name")
        elif raw_name != name:
            errors.append(f"Row {idx} ({name!r}): leading or trailing whitespace in name")
        elif any(ch in '"\\' or unicodedata.category(ch) in ("Cc", "Cf") for ch in name):
            errors.append(f"Row {idx} ({name!r}): quote, backslash, control or format character in name")
        elif all(unicodedata.category(ch)[0] in ("C", "Z") for ch in name):
            errors.append(f"Row {idx} ({name!r}): invisible or separator-only name")
        elif key in seen:
            errors.append(f"Row {idx} ({name!r}): duplicate ingredient name (first on row {seen[key]})")
        else:
            seen[key] = idx
        if (row.get("role") or "").strip() not in CPG_ROLES:
            errors.append(f"Row {idx} ({name}): unknown role {row.get('role')!r}")
        try:
            vals = {f: tuple(Fraction(parse_decimal(row.get(f"{f}_{k}")))
                             for k in ("min", "nom", "max"))
                    for f in CPG_ALL_FIELDS}
            cost = Fraction(parse_decimal(row.get("cost_per_kg")))
        except ValueError as exc:
            errors.append(f"Row {idx} ({name}): {exc}")
            continue
        for f, (lo, nom, hi) in vals.items():
            if not (0 <= lo <= nom <= hi <= 1):
                errors.append(f"Row {idx} ({name}) {f}: invalid bounds [{lo}, {nom}, {hi}]")
        if cost < 0:
            errors.append(f"Row {idx} ({name}): negative cost")
        if sum((vals[f][1] for f in CPG_FIELDS), Fraction(0)) + vals["residual"][1] != 1:
            errors.append(f"Row {idx} ({name}): seven nominal fractions + residual_nom != 1")
        if vals["sodium"][2] > vals["residual"][0]:
            errors.append(f"Row {idx} ({name}): sodium_max > residual_min")
        s_lo, s_hi = 1 - vals["residual"][2], 1 - vals["residual"][0]
        lo_sum = sum((vals[f][0] for f in CPG_FIELDS), Fraction(0))
        hi_sum = sum((vals[f][2] for f in CPG_FIELDS), Fraction(0))
        if not (s_lo <= s_hi and lo_sum <= s_hi and s_lo <= hi_sum):
            errors.append(f"Row {idx} ({name}): empty macronutrient slab")
    if errors:
        raise ValueError("CPG CSV validation failed:\n  " + "\n  ".join(errors))
    return rows


def load_cpg_ingredients(csv_path: Path) -> list[CpgIngredient]:
    out = []
    for r in validate_cpg_csv(csv_path):
        def num(key):
            return Fraction(parse_decimal(r[key]))

        def iv(f):
            return (num(f"{f}_min"), num(f"{f}_max"))
        out.append(CpgIngredient(r["ingredient"], r["role"].strip(), tuple(iv(f) for f in CPG_FIELDS),
                                 iv("residual"), iv("sodium"), num("cost_per_kg"),
                                 tuple(num(f"{f}_nom") for f in CPG_FIELDS), num("residual_nom"),
                                 num("sodium_nom")))
    return out


def cpg_interval_valid(iv) -> bool:
    """A two-element unit interval `0 <= lo <= hi <= 1`; never raises on a wrong arity."""
    return isinstance(iv, (tuple, list)) and len(iv) == 2 and unit_interval(iv)


def cpg_ingredient_shape_valid(s) -> bool:
    """Structural guard (P7-01): a `CpgIngredient` with a known role, exactly seven coordinate
    intervals and two-element residual and sodium intervals. Lean's seven-field `CpgComp` has no
    eighth (or missing sixth) coordinate, so Python must not truncate with `zip`."""
    return (isinstance(s, CpgIngredient) and isinstance(s.role, str) and s.role in CPG_ROLES
            and isinstance(s.comp, (tuple, list)) and len(s.comp) == 7
            and all(cpg_interval_valid(iv) for iv in s.comp)
            and cpg_interval_valid(s.residual) and cpg_interval_valid(s.sodium))


def cpg_slab(s: CpgIngredient):
    """(lo, hi, sumLo, sumHi) of Lean `CpgIngredient.toSlabBox`. Raises ValueError unless there
    are exactly seven coordinates and every interval has two ends."""
    comp = s.comp
    if not isinstance(comp, (tuple, list)) or len(comp) != 7:
        raise ValueError(f"CPG ingredient {s.name!r} must have exactly 7 coordinate intervals")
    for iv in (*comp, s.residual):
        if not isinstance(iv, (tuple, list)) or len(iv) != 2:
            raise ValueError(f"CPG ingredient {s.name!r} has an interval without two ends")
    return ([iv[0] for iv in comp], [iv[1] for iv in comp], 1 - s.residual[1], 1 - s.residual[0])


def cpg_coeff(k) -> list:
    """A seven-coordinate linear functional; raises ValueError on any other length."""
    k = list(k)
    if len(k) != 7:
        raise ValueError(f"CPG functional must have 7 coefficients, got {len(k)}")
    return k


def g_slab_upper(k, s: CpgIngredient) -> Fraction:
    k = cpg_coeff(k)
    lo, hi, s_lo, s_hi = cpg_slab(s)
    return slab_upper_vec(k, lo, hi, s_lo, s_hi)


def g_slab_lower(k, s: CpgIngredient) -> Fraction:
    return -g_slab_upper([-v for v in cpg_coeff(k)], s)


def g_box_upper(k, s: CpgIngredient) -> Fraction:
    k = cpg_coeff(k)
    lo, hi, _, _ = cpg_slab(s)
    return box_upper(k, lo, hi)


def g_box_lower(k, s: CpgIngredient) -> Fraction:
    return -g_box_upper([-v for v in cpg_coeff(k)], s)


def is_exact_grid_step(q, step) -> bool:
    """Lean `isExactGridStep`: `q` is a non-negative integer multiple of `step`."""
    r = Fraction(q) / Fraction(step)
    return r.denominator == 1 and r >= 0


def cpg_label_valid(lbl: CpgLabel) -> bool:
    """Lean `checkCpgLabelValid` (21 CFR 101.9(c) rounding grid)."""
    def cal(v):
        return v == 0 or (5 <= v <= 50 and is_exact_grid_step(v, 5)) or (v > 50 and is_exact_grid_step(v, 10))

    def fat(v):
        return (v == 0 or (Fraction(1, 2) <= v <= 5 and is_exact_grid_step(v, Fraction(1, 2)))
                or (v > 5 and is_exact_grid_step(v, 1)))

    def gram(v):
        return v == 0 or (v >= 1 and is_exact_grid_step(v, 1))

    def na(v):
        return v == 0 or (5 <= v <= 140 and is_exact_grid_step(v, 5)) or (v > 140 and is_exact_grid_step(v, 10))
    v = [Fraction(x) for x in (lbl.serving, lbl.calories, lbl.total_fat, lbl.sat_fat, lbl.fiber,
                               lbl.protein, lbl.sodium_mg)]
    return (v[0] > 0 and cal(v[1]) and fat(v[2]) and fat(v[3]) and v[3] <= v[2] and gram(v[4])
            and gram(v[5]) and na(v[6]))


def _band(v, lo, hi) -> bool:
    return lo <= v < hi


def cpg_calories_matches_rep(v, d) -> bool:
    """Lean `cpgCaloriesMatchesRep`: 21 CFR 101.9(c)(1) half-up rounding of `v` kcal gives `d`."""
    v, d = Fraction(v), Fraction(d)
    on = d == 0 or (5 <= d <= 50 and is_exact_grid_step(d, 5)) or (d > 50 and is_exact_grid_step(d, 10))
    if not on:
        return False
    if d == 0:
        return _band(v, 0, 5)
    if d == 5:
        return _band(v, 5, Fraction(15, 2))
    if d < 50:
        return _band(v, d - Fraction(5, 2), d + Fraction(5, 2))
    if d == 50:
        return _band(v, Fraction(95, 2), 55)
    return _band(v, d - 5, d + 5)


def cpg_fat_matches_rep(v, d) -> bool:
    """Lean `cpgFatMatchesRep`: 101.9(c)(2) rounding (0 below 0.5 g, 0.5 g steps to 5 g, then 1 g)."""
    v, d = Fraction(v), Fraction(d)
    on = (d == 0 or (Fraction(1, 2) <= d <= 5 and is_exact_grid_step(d, Fraction(1, 2)))
          or (d > 5 and is_exact_grid_step(d, 1)))
    if not on:
        return False
    if d == 0:
        return _band(v, 0, Fraction(1, 2))
    if d == Fraction(1, 2):
        return _band(v, Fraction(1, 2), Fraction(3, 4))
    if d < 5:
        return _band(v, d - Fraction(1, 4), d + Fraction(1, 4))
    if d == 5:
        return _band(v, Fraction(19, 4), Fraction(11, 2))
    return _band(v, d - Fraction(1, 2), d + Fraction(1, 2))


def cpg_gram_matches_rep(v, d) -> bool:
    """Lean `cpgGramMatchesRep` (fiber, protein; 101.9(c)(6)-(7)). `[1/2, 1)` g is declared as
    "less than 1 g" text, which no numeric `d` matches."""
    v, d = Fraction(v), Fraction(d)
    if not (d == 0 or (d >= 1 and is_exact_grid_step(d, 1))):
        return False
    if d == 0:
        return _band(v, 0, Fraction(1, 2))
    if d == 1:
        return _band(v, 1, Fraction(3, 2))
    return _band(v, d - Fraction(1, 2), d + Fraction(1, 2))


def cpg_sodium_matches_rep(v, d) -> bool:
    """Lean `cpgSodiumMatchesRep`: 101.9(c)(4) rounding (0 below 5 mg, 5 mg steps to 140, then 10)."""
    v, d = Fraction(v), Fraction(d)
    on = d == 0 or (5 <= d <= 140 and is_exact_grid_step(d, 5)) or (d > 140 and is_exact_grid_step(d, 10))
    if not on:
        return False
    if d == 0:
        return _band(v, 0, 5)
    if d == 5:
        return _band(v, 5, Fraction(15, 2))
    if d < 140:
        return _band(v, d - Fraction(5, 2), d + Fraction(5, 2))
    if d == 140:
        return _band(v, Fraction(275, 2), 145)
    return _band(v, d - 5, d + 5)


def cpg_rep_values(lbl: CpgLabel, xs, comps, nas) -> dict:
    """Per-serving representative quantities of a realization: weights `xs`, lots `comps`
    (seven fractions each), sodium fractions `nas` (Lean `gRealSum` / `gNaSum`)."""
    xs, comps, nas = [Fraction(x) for x in xs], [tuple(c) for c in comps], [Fraction(n) for n in nas]
    if not (len(xs) == len(comps) == len(nas)) or any(len(c) != 7 for c in comps):
        raise ValueError("weights, lots and sodium contents must align, with 7 fractions per lot")
    s = Fraction(lbl.serving)

    def real(k):
        return s * sum((x * dot(list(k), list(c)) for x, c in zip(xs, comps)), Fraction(0))
    return {"kcal": real(CPG_K["kcal"]), "fat": real(CPG_K["fat"]), "sfat": real(CPG_K["sfat"]),
            "fib": real(CPG_K["fib"]), "prot": real(CPG_K["prot"]),
            "na": 1000 * s * sum((x * n for x, n in zip(xs, nas)), Fraction(0))}


def cpg_rep_rounding_failures(lbl: CpgLabel, ings, xs, comps, nas) -> list[str]:
    """Mirror of Lean `checkCpgRepRounding`: the nutrients whose representative per-serving value
    does not round (21 CFR 101.9(c) half-up) to the declared value; `"label"` first if the label
    is off the grid. `ings` must align with `xs` (the lots `comps` realize them)."""
    if len(list(ings)) != len(list(xs)):
        raise ValueError("ingredients and weights must align")
    v = cpg_rep_values(lbl, xs, comps, nas)
    out = [] if cpg_label_valid(lbl) else ["label"]
    checks = (("kcal", cpg_calories_matches_rep, lbl.calories), ("fat", cpg_fat_matches_rep, lbl.total_fat),
              ("sfat", cpg_fat_matches_rep, lbl.sat_fat), ("fib", cpg_gram_matches_rep, lbl.fiber),
              ("prot", cpg_gram_matches_rep, lbl.protein), ("na", cpg_sodium_matches_rep, lbl.sodium_mg))
    return out + [name for name, fn, d in checks if not fn(v[name], d)]


def cpg_rep_rounding_valid(lbl: CpgLabel, ings, xs, comps, nas) -> bool:
    return not cpg_rep_rounding_failures(lbl, ings, xs, comps, nas)


def cpg_limits_valid(lim: CpgLimits) -> bool:
    """Lean `checkCpgLimitsValid`."""
    unit = (lim.min_grain, lim.max_insol, lim.min_cocoa, lim.min_nut, lim.min_binder, lim.min_salt,
            lim.max_salt, lim.min_moisture, lim.max_moisture)
    return (isinstance(lim.label, CpgLabel) and cpg_label_valid(lim.label)
            and all(0 <= Fraction(v) <= 1 for v in unit)
            and lim.min_salt <= lim.max_salt and lim.min_moisture <= lim.max_moisture
            and lim.max_fat_claim_g >= 0 and lim.min_high_fiber_g >= 0 and lim.max_low_sodium_mg >= 0)


def cpg_trim(name: str) -> str:
    """Lean `cpgTrimName`: strip `Char.isWhitespace` (space, tab, CR, LF) at both ends."""
    return name.strip(DAIRY_WS)


def cpg_line_valid(s: CpgIngredient) -> bool:
    """Lean `checkCpgIngredientValid` (weight sign is checked on the blend). A role outside
    `CPG_ROLES` has no Lean constructor and is rejected first; so is any ingredient whose
    shape is not seven two-ended coordinate intervals plus residual and sodium (P7-01)."""
    if not cpg_ingredient_shape_valid(s):
        return False
    lo, hi, s_lo, s_hi = cpg_slab(s)
    return (bool(cpg_trim(s.name)) and s.cost >= 0
            and all(unit_interval(iv) for iv in (*s.comp, s.residual, s.sodium))
            and s.sodium[1] <= s.residual[0]
            and all(a <= b for a, b in zip(lo, hi)) and s_lo <= s_hi
            and sum(lo, Fraction(0)) <= s_hi and s_lo <= sum(hi, Fraction(0)))


def cpg_duplicates_consistent(ings) -> bool:
    """Lean `checkCpgDuplicatesConsistent`, on trimmed names."""
    def meta(s):
        return (s.role, s.comp, s.residual, s.sodium, s.cost)
    return all(cpg_trim(a.name) != cpg_trim(b.name) or meta(a) == meta(b) for a in ings for b in ings)


def cpg_scale_valid(ings, taus, batch) -> bool:
    """Lean `checkCpgScaleValid`; strict length so `zip` never truncates."""
    taus = [Fraction(t) for t in taus]
    return (len(taus) == len(ings) and Fraction(batch) > 0 and all(t >= 0 for t in taus)
            and sum(taus, Fraction(0)) < 1)


def cpg_rows(lim: CpgLimits, ings, box: bool = False):
    """Exact mirror of Lean `cpgRow` / `cpgBoxRow` (20 rows)."""
    up, lo = (g_box_upper, g_box_lower) if box else (g_slab_upper, g_slab_lower)
    ings = list(ings)
    lab, K, s = lim.label, CPG_K, lim.label.serving

    def ind(role):
        return [Fraction(1) if i.role == role else Fraction(0) for i in ings]

    def neg(v):
        return [-x for x in v]
    na_hi = [-i.sodium[1] for i in ings]
    return [([Fraction(1)] * len(ings), Fraction(1)), ([Fraction(-1)] * len(ings), Fraction(-1)),
            (ind("grain_base"), lim.min_grain), (neg(ind("insoluble_fiber")), -lim.max_insol),
            (ind("cocoa_flavor"), lim.min_cocoa), (ind("nut_seed"), lim.min_nut),
            (ind("binder_syrup"), lim.min_binder), (ind("salt"), lim.min_salt),
            (neg(ind("salt")), -lim.max_salt),
            ([-up(K["kcal"], i) for i in ings], -(Fraction(6, 5) * lab.calories / s)),
            ([-up(K["fat"], i) for i in ings], -(Fraction(6, 5) * lab.total_fat / s)),
            ([-up(K["fat"], i) for i in ings], -(lim.max_fat_claim_g / s)),
            ([-up(K["sfat"], i) for i in ings], -(Fraction(6, 5) * lab.sat_fat / s)),
            ([lo(K["fib"], i) for i in ings], lab.fiber / s),
            ([lo(K["fib"], i) for i in ings], lim.min_high_fiber_g / s),
            ([lo(K["prot"], i) for i in ings], Fraction(4, 5) * lab.protein / s),
            (list(na_hi), -(Fraction(6, 5) * lab.sodium_mg / (1000 * s))),
            (list(na_hi), -(lim.max_low_sodium_mg / (1000 * s))),
            ([lo(K["mois"], i) for i in ings], lim.min_moisture),
            ([-up(K["mois"], i) for i in ings], -lim.max_moisture)]


def require_cpg_ingredients(lim: CpgLimits, ings) -> None:
    if not cpg_limits_valid(lim):
        raise ValueError("invalid CPG limits (rounding grid or bounds)")
    if not all(cpg_line_valid(s) for s in ings):
        raise ValueError("invalid CPG ingredient (role, name, bounds, sodium/ash or empty slab)")
    if not cpg_duplicates_consistent(ings):
        raise ValueError("duplicate ingredient names with inconsistent metadata")


def build_cpg_lp(lim: CpgLimits, ings, box: bool = False) -> LP:
    ings = list(ings)
    require_cpg_ingredients(lim, ings)
    rows = cpg_rows(lim, ings, box)
    return LP([r[0] for r in rows], [r[1] for r in rows], [s.cost for s in ings])


def nominal_cpg(s: CpgIngredient) -> CpgIngredient:
    """Lean `nominalCpgIngredient`: point boxes at nominal, residual 1 - sum, sodium nominal.
    Raises ValueError unless there are seven nominal fractions in [0, 1] with sum <= 1 and a
    sodium nominal in [0, 1]."""
    nom = s.nominal
    if not (isinstance(nom, (tuple, list)) and len(nom) == 7):
        raise ValueError(f"CPG ingredient {s.name!r} must have exactly 7 nominal fractions")
    if any(not 0 <= Fraction(v) <= 1 for v in nom) or sum((Fraction(v) for v in nom), Fraction(0)) > 1:
        raise ValueError(f"CPG ingredient {s.name!r} has nominal fractions outside [0, 1] or sum > 1")
    if not (isinstance(s.sodium_nom, (Fraction, int)) and 0 <= s.sodium_nom <= 1):
        raise ValueError(f"CPG ingredient {s.name!r} has a sodium nominal outside [0, 1]")
    rn = 1 - sum(s.nominal, Fraction(0))
    return replace(s, comp=tuple((v, v) for v in s.nominal), residual=(rn, rn),
                   sodium=(s.sodium_nom, s.sodium_nom))


def build_cpg_scale_lp(lim: CpgLimits, ings, taus) -> LP:
    """Mirror of Lean `buildCpgScaleLP`: rows 0-1 unshifted, rows 2-19 shifted by
    sum |a_j - rhs| tau_j. Raises ValueError on inputs `checkCpgScaleOptimal` rejects."""
    ings = list(ings)
    require_cpg_ingredients(lim, ings)
    taus = [Fraction(t) for t in taus]
    if len(taus) != len(ings):
        raise ValueError(f"len(taus) = {len(taus)} != len(ingredients) = {len(ings)}")
    if any(t < 0 for t in taus) or sum(taus, Fraction(0)) >= 1:
        raise ValueError("tolerances must be non-negative with sum < 1")
    out = []
    for i, (a, rhs) in enumerate(cpg_rows(lim, ings)):
        shift = Fraction(0) if i in (0, 1) else sum((qabs(aj - rhs) * t for aj, t in zip(a, taus)),
                                                    Fraction(0))
        out.append((a, rhs + shift))
    return LP([r[0] for r in out], [r[1] for r in out], [s.cost for s in ings])


def cpg_batch_inputs_valid(lim: CpgLimits, ings, masses, taus, batch) -> bool:
    """Lean `checkCpgBatchInputsValid` plus the `0 < sum(M - B tau)` guard of `checkCpgBatch`.
    Copies its inputs; caller lists and tuples are never mutated."""
    ings, masses, taus = _seq(ings, "ings"), _seq(masses, "masses"), _seq(taus, "taus")
    masses, taus = [Fraction(m) for m in masses], [Fraction(t) for t in taus]
    if len(masses) != len(ings) or len(taus) != len(ings):
        return False
    return (cpg_limits_valid(lim) and all(cpg_line_valid(s) for s in ings)
            and cpg_duplicates_consistent(ings) and cpg_scale_valid(ings, taus, batch)
            and all(m >= 0 for m in masses) and sum(masses, Fraction(0)) == Fraction(batch)
            and sum((m - Fraction(batch) * t for m, t in zip(masses, taus)), Fraction(0)) > 0)


def cpg_batch_failures(lim: CpgLimits, ings, masses, taus=None, batch=DEFAULT_CPG_BATCH) -> list[int]:
    """Mirror of Lean `checkCpgBatchRows`. Raises ValueError on malformed inputs."""
    taus = DEFAULT_CPG_TAUS if taus is None else taus
    ings, masses, taus = _seq(ings, "ings"), _seq(masses, "masses"), _seq(taus, "taus")
    if not cpg_batch_inputs_valid(lim, ings, masses, taus, batch):
        raise ValueError("malformed CPG batch inputs (see checkCpgBatchInputsValid)")
    ings = list(ings)
    masses = [Fraction(m) for m in masses]
    taus = [Fraction(t) for t in taus]
    batch = Fraction(batch)
    return [i for i, (a, rhs) in enumerate(cpg_rows(lim, ings)) if i not in (0, 1) and
            sum((lower_term(aj - rhs, m - batch * t, m + batch * t)
                 for aj, m, t in zip(a, masses, taus)), Fraction(0)) < 0]


def check_cpg_batch(lim: CpgLimits, ings, masses, taus=None, batch=DEFAULT_CPG_BATCH) -> bool:
    """Mirror of Lean `checkCpgBatch` (Tier 1, generic)."""
    taus = DEFAULT_CPG_TAUS if taus is None else taus
    ings, masses, taus = _seq(ings, "ings"), _seq(masses, "masses"), _seq(taus, "taus")
    if not cpg_batch_inputs_valid(lim, ings, masses, taus, batch):
        return False
    return not cpg_batch_failures(lim, ings, masses, taus, batch)


def cpg_names_trimmed_distinct(ings) -> bool:
    """Lean `checkCpgNamesTrimmedDistinct`."""
    ns = [cpg_trim(s.name) for s in ings]
    return all(ns) and len(set(ns)) == len(ns)


def check_designated_cpg_batch(lim: CpgLimits, ings, masses, taus=None,
                               batch=DEFAULT_CPG_BATCH) -> bool:
    """Mirror of Lean `checkDesignatedCpgBatch` (Tier 2): `DEFAULT_CPG_LIMITS`, 500 kg with
    `DEFAULT_CPG_TAUS`, canonical role order, distinct non-blank trimmed names, 0.1 kg grid,
    and `check_cpg_batch`."""
    taus = DEFAULT_CPG_TAUS if taus is None else taus
    ings, masses, taus = _seq(ings, "ings"), _seq(masses, "masses"), _seq(taus, "taus")
    ings, masses, taus = list(ings), [Fraction(m) for m in masses], tuple(Fraction(t) for t in taus)
    return (lim == DEFAULT_CPG_LIMITS and Fraction(batch) == DEFAULT_CPG_BATCH
            and taus == DEFAULT_CPG_TAUS
            and tuple(s.role for s in ings) == CANONICAL_CPG_ROLES
            and cpg_names_trimmed_distinct(ings)
            and all((m * 10).denominator == 1 for m in masses)
            and check_cpg_batch(lim, ings, masses, taus, batch))


def check_frozen_cpg_batch_sheet(ings, masses) -> bool:
    """Mirror of Lean `checkFrozenCpgBatchSheet` (Tier 3): the ingredients must be exactly the
    frozen benchmark `FROZEN_CPG_INGREDIENTS` (Lean `bars7`), then the designated check."""
    ings, masses = _seq(ings, "ings"), _seq(masses, "masses")
    return (tuple(ings) == FROZEN_CPG_INGREDIENTS and len(masses) == 7
            and check_designated_cpg_batch(DEFAULT_CPG_LIMITS, ings, masses))


def min_fiber_lot(s: CpgIngredient):
    """A residual-closed lot attaining the slab minimum of dietary fiber (Case B2 adversary):
    fiber coordinates at their floor, the other coordinates raised from their floor in order until
    the sum reaches 1 - residual.hi."""
    v = [iv[0] for iv in s.comp]
    need = (1 - s.residual[1]) - sum(v, Fraction(0))
    for j in (0, 1, 2, 3, 6):
        if need <= 0:
            break
        add = min(need, s.comp[j][1] - s.comp[j][0])
        v[j] += add
        need -= add
    if need > 0 or v[4] + v[5] != g_slab_lower(CPG_K["fib"], s):
        raise ValueError(f"no fiber-minimal lot for {s.name}")
    return tuple(v)


def lean_cpg(s: CpgIngredient) -> str:
    ivs = ", ".join(f"⟨{q(lo)}, {q(hi)}⟩" for lo, hi in (*s.comp, s.residual, s.sodium))
    return f"⟨{lean_str(s.name)}, .{CPG_ROLES[s.role]}, {ivs}, {q(s.cost)}⟩"


def lean_cpg_comp(c) -> str:
    return "⟨" + ", ".join(q(v) for v in c) + "⟩"


def render_phase7(csv_path: Path) -> tuple:
    lim = DEFAULT_CPG_LIMITS
    ings = load_cpg_ingredients(csv_path)
    noms = [nominal_cpg(s) for s in ings]
    nom = solve_exact(build_cpg_lp(lim, noms))
    boxc = solve_exact(build_cpg_lp(lim, ings, box=True))
    slab = solve_exact(build_cpg_lp(lim, ings))
    box_lp = build_cpg_lp(lim, ings, box=True)
    box_lhs = mat_vec(box_lp.A, slab.x)
    box_failed = [i for i in range(CPG_M) if box_lhs[i] < box_lp.b[i]]
    tight = replace(lim, label=replace(lim.label, calories=TIGHT_CPG_CALORIES))
    tight_box = build_cpg_lp(tight, ings, box=True)
    if highs(tight_box).status != 2:
        raise ValueError("tight-calorie box LP is not infeasible")
    tight_ray = farkas_ray(tight_box)
    tight_slab = solve_exact(build_cpg_lp(tight, ings))
    scale = solve_exact(build_cpg_scale_lp(lim, ings, DEFAULT_CPG_TAUS))
    exact_domain = all(x >= t for x, t in zip(scale.x, DEFAULT_CPG_TAUS))
    # Fail closed: the template states this claim as a kernel theorem (`decide +kernel`), so a
    # custom CSV that breaks it must stop here, before any output is written.
    if not exact_domain:
        raise ValueError("CPG scale optimum is outside the exact weighing domain "
                         "(scale_exact_domain would not check)")
    sheet = list(CPG_BATCH_SHEET)
    if not check_designated_cpg_batch(lim, ings, sheet):
        raise ValueError("designated batch sheet fails")
    batch_cost = dot([s.cost for s in ings], sheet) / sum(sheet)
    prot_lo = [g_slab_lower(CPG_K["prot"], s) for s in ings]
    worst, worst_m = None, None
    for signs in itertools.product((-1, 1), repeat=len(ings)):
        m = [mm + sg * DEFAULT_CPG_BATCH * t for mm, sg, t in zip(sheet, signs, DEFAULT_CPG_TAUS)]
        v = dot(prot_lo, m) / sum(m) * lim.label.serving
        if worst is None or v < worst:
            worst, worst_m = v, m
    b1_lim = replace(lim, label=replace(lim.label, fiber=Fraction(0)))
    b1 = solve_exact(build_cpg_lp(b1_lim, noms))
    b1_fiber = dot([sum(s.nominal[4:6]) for s in ings], b1.x) * lim.label.serving
    lots = [min_fiber_lot(s) for s in ings]
    b2_fiber = dot(nom.x, [c[4] + c[5] for c in lots]) * lim.label.serving
    slab_fiber = dot([g_slab_lower(CPG_K["fib"], s) for s in ings], slab.x) * lim.label.serving
    c_lim = replace(lim, label=replace(lim.label, calories=CASE_C_CPG_CALORIES))
    c_lp = build_cpg_lp(c_lim, ings)
    if highs(c_lp).status != 2:
        raise ValueError("CPG Case C is not infeasible")
    c_ray = farkas_ray(c_lp)
    s_lp = build_cpg_lp(lim, ings)
    d_failed = []
    for x in CASE_D_CPG:
        lhs = mat_vec(s_lp.A, list(x))
        d_failed.append([i for i in range(CPG_M) if lhs[i] < s_lp.b[i]])

    def f6(v):
        return f"{float(v):.6f}"
    tok = {
        "ings": ",\n  ".join(lean_cpg(s) for s in ings),
        "noms": ",\n  ".join(f"⟨{lean_cpg_comp(s.nominal)}, {q(s.sodium_nom)}⟩" for s in ings),
        "nominal": lean_cert(nom), "nominal_obj": q(nom.obj), "nominal_float": f6(nom.obj),
        "box": lean_cert(boxc), "box_obj": q(boxc.obj), "box_float": f6(boxc.obj),
        "slab": lean_cert(slab), "slab_obj": q(slab.obj), "slab_float": f6(slab.obj),
        "box_por": q(boxc.obj - nom.obj), "slab_por": q(slab.obj - nom.obj),
        "saving": q(boxc.obj - slab.obj), "saving_float": f6(boxc.obj - slab.obj),
        "box_failed": "[" + ", ".join(str(i) for i in box_failed) + "]",
        "tight_cal": q(TIGHT_CPG_CALORIES), "tight_ray": qlist(tight_ray),
        "tight": lean_cert(tight_slab), "tight_obj": q(tight_slab.obj), "tight_float": f6(tight_slab.obj),
        "scale": lean_cert(scale), "scale_obj": q(scale.obj), "scale_float": f6(scale.obj),
        "sheet": qlist(sheet), "batch_cost": q(batch_cost), "batch_float": f6(batch_cost),
        "worst_m": qlist(worst_m), "worst": q(worst), "worst_margin": q(worst - Fraction(16, 5)),
        "b1": lean_cert(b1), "b1_obj": q(b1.obj), "b1_float": f6(b1.obj), "b1_fiber": q(b1_fiber),
        "lots": ", ".join(f"⟨{lean_cpg_comp(c)}, {q(s.sodium[0])}⟩" for c, s in zip(lots, ings)),
        "b2_fiber": q(b2_fiber), "slab_fiber": q(slab_fiber),
        "c_cal": q(CASE_C_CPG_CALORIES), "c_ray": qlist(c_ray),
        "d1": qlist(CASE_D_CPG[0]), "d2": qlist(CASE_D_CPG[1]),
        "d1_failed": "[" + ", ".join(str(i) for i in d_failed[0]) + "]",
        "d2_failed": "[" + ", ".join(str(i) for i in d_failed[1]) + "]",
    }
    import re
    if tuple(ings) == FROZEN_CPG_INGREDIENTS:
        tok["provenance"] = "data/cpg_bar_ingredients.csv"
    else:
        tok["provenance"] = (f"{_lean_comment_text(csv_path.name)} (CUSTOM CSV, differs from FROZEN_CPG_INGREDIENTS; "
                             "bars7 reflects caller inputs, not the frozen benchmark)")
    # Single pass over the template only: substituted text (e.g. a name containing `@@x@@`)
    # is never rescanned.
    template = LEAN_TEMPLATE_P7
    if not (tuple(ings) == FROZEN_CPG_INGREDIENTS):
        template = option_a_template(LEAN_TEMPLATE_P7, "bars7", "List CpgIngredient", "FROZEN_CPG_INGREDIENTS")
        tok["canonical_rows"] = ",\n  ".join(lean_cpg(s) for s in FROZEN_CPG_INGREDIENTS)
    text = _fill_template(template, tok)
    return text, {"nominal_obj": nom.obj, "box_obj": boxc.obj, "slab_obj": slab.obj, "slab_x": slab.x,
            "box_por": boxc.obj - nom.obj, "slab_por": slab.obj - nom.obj,
            "saving": boxc.obj - slab.obj, "box_failed_rows": box_failed, "tight_ray": tight_ray,
            "tight_obj": tight_slab.obj, "scale_obj": scale.obj, "scale_x": scale.x,
            "exact_domain": exact_domain, "batch_cost": batch_cost, "worst_protein": worst,
            "b1_obj": b1.obj, "b1_x": b1.x, "b1_fiber": b1_fiber, "b2_fiber": b2_fiber,
            "slab_fiber": slab_fiber, "case_c_ray": c_ray, "case_d_failed_rows": d_failed}


LEAN_TEMPLATE_P7 = """-- GENERATED by python/solve_and_emit.py --emit-phase7 from @@provenance@@.
-- Do not edit by hand. Phase 7 (SPEC.md §10): a cold-pressed 40 g grain bar labeled under
-- 21 CFR 101.9 (rounding grid, Class I/II tolerances, 120% caps), 101.12 (RACC 40 g), 101.54(b)
-- High Fiber, 101.54(d)(1) disclosure-free fat, 101.61(b)(4) Low Sodium and 101.13(h)(1), on the
-- untouched SlabCore. Every ingredient lot has seven disjoint fractions closed by a residual ash
-- interval, with sodium inside the ash. `Lcpg` is the modeled baseline (statutory rows plus house
-- role specs). COA intervals in data/cpg_bar_ingredients.csv are synthetic benchmark assumptions.
-- `Lcpg` declares a synthetic enforcement-tolerance challenge (101.9(g)(4)-(5)), not a
-- representative Nutrition Facts panel: the nominal sheet rounds (101.9(c), half-up) to
-- 120 kcal, 2.5 g fat, 0.5 g sat fat, 7 g fiber, 4 g protein, 95 mg sodium
-- (`checkCpgRepRounding`, Phase7Regressions `Phase7Gate3`). Claims are modeled for the 40 g
-- grain-bar RACC only (no small-RACC per-50 g clauses). Fiber fractions are compositional, not
-- FDA dietary-fiber eligibility; protein is Class II and indigenous, with no PDCAAS; the
-- disclosure check covers fat, saturated fat and sodium, not cholesterol.
-- Trusted, not proved: supplier COA honesty and identity, AOAC composite variance (101.9(g)(2)),
-- bake loss (cold-pressed, yield 1), sugars, cholesterol, trans fat, micronutrients, PDCAAS,
-- allergens, net-weight checkweighing, and real scale delivery outside the declared box.
-- HiGHS only chooses a basis; exact rational certificates are rebuilt in Python and re-checked
-- by the kernel. Units: USD per kg of bar mix; batch sheets in kg; label values per 40 g bar.
import RobustFormulation.CpgLabeling

namespace RobustFormulation.Phase7Witnesses
open RobustFormulation

set_option maxHeartbeats 16000000

/-- Ingredients from the CPG CSV (canonical order: rolled oats, chicory inulin, oat hull fiber,
    cocoa powder, almond butter, brown rice syrup, sea salt). -/
def bars7 : List CpgIngredient := [
  @@ings@@]

/-- Nominal lots (seven fractions, sodium). -/
def nomsCpg : List CpgNom := [
  @@noms@@]

/-- The designated limits and label. -/
def Lcpg : CpgLimits := defaultCpgLimits

/-! ## Optimal certificates and the Price of Robustness -/

/-- Nominal optimum: $@@nominal_float@@/kg. -/
def nominalCert : PrimalDualCert := @@nominal@@
/-- Independent-box optimum: $@@box_float@@/kg. -/
def boxCert : PrimalDualCert := @@box@@
/-- `SlabBox 7` optimum: $@@slab_float@@/kg. -/
def slabCert : PrimalDualCert := @@slab@@

theorem nominal_optimal :
    checkCpgSlabOptimal Lcpg (nominalCpgIngredients bars7 nomsCpg) nominalCert = true := by
  decide +kernel
theorem box_optimal : checkCpgBoxOptimal Lcpg bars7 boxCert = true := by decide +kernel
theorem slab_optimal : checkCpgSlabOptimal Lcpg bars7 slabCert = true := by decide +kernel

/-- Designated Price of Robustness check: bound to `Lcpg`, `bars7`, `nomsCpg`, `ε = 0`. -/
def checkDesignatedCpgPoR (rob nom : PrimalDualCert) : Bool :=
  checkCpgSlabPoR Lcpg bars7 nomsCpg rob nom

theorem designated_cpg_bindings :
    checkDesignatedCpgPoR = checkCpgSlabPoR defaultCpgLimits bars7 nomsCpg := rfl
theorem cpg_designated_por_certified : checkDesignatedCpgPoR slabCert nominalCert = true := by
  decide +kernel

theorem cpg_nominal_value : nominalCert.primalObj = @@nominal_obj@@ := by decide +kernel
theorem cpg_box_value : boxCert.primalObj = @@box_obj@@ := by decide +kernel
theorem cpg_slab_value : slabCert.primalObj = @@slab_obj@@ := by decide +kernel
theorem cpg_box_por : boxCert.primalObj - nominalCert.primalObj = @@box_por@@ := by decide +kernel
theorem cpg_slab_por : slabCert.primalObj - nominalCert.primalObj = @@slab_por@@ := by decide +kernel
/-- Box over-conservatism removed by the slab: $@@saving_float@@/kg. -/
theorem cpg_box_saving : boxCert.primalObj - slabCert.primalObj = @@saving@@ := by decide +kernel

/-! ## Slab versus independent box -/

def slabBlend : CpgBlend := cpgBlendOf bars7 (Vec.ofList slabCert.primal)

theorem separation_slab_verified : evaluateFrozenCpgBenchmark slabBlend = .verified := by
  decide +kernel
theorem separation_box_indeterminate : evaluateCpgBox Lcpg slabBlend = .indeterminate := by
  decide +kernel
/-- The slab optimum fails only the independent-box calorie row. -/
theorem separation_box_failed_rows :
    (List.range 20).filter (fun i => !decide ((buildCpgBoxLP Lcpg bars7).b i ≤
      mulVec (buildCpgBoxLP Lcpg bars7).A 7 (Vec.ofList slabCert.primal) i)) = @@box_failed@@ := by
  decide +kernel
theorem slabBlend_compliant : CpgSlabCompliant Lcpg slabBlend :=
  evaluateFrozenCpgBenchmark_verified_sound _ separation_slab_verified
/-- No 21 CFR 101.13(h)(1) disclosure is triggered on any admissible realization. -/
theorem slabBlend_disclosure_clear :
    ∀ r na, RealizesCpg slabBlend r → RealizesNa slabBlend na →
      40 * gRealSum cpgTotalFatK slabBlend r ≤ 13 ∧ 40 * gRealSum cpgSatFatK slabBlend r ≤ 4 ∧
      40 * 1000 * gNaSum slabBlend na ≤ 480 :=
  fun r na hr hn => cpgCompliant_disclosure_clear (slabBlend_compliant r na hr hn)

/-! ## Tight calories (@@tight_cal@@ kcal): box infeasible, slab verified -/

def LtightCal : CpgLimits := { Lcpg with label := { Lcpg.label with declCalories := @@tight_cal@@ } }
def tightBoxRay : FarkasCert := ⟨@@tight_ray@@⟩
/-- Tight-calorie slab optimum: $@@tight_float@@/kg. -/
def tightCert : PrimalDualCert := @@tight@@

theorem tightCal_box_ray_checks :
    checkFarkasIneq (buildCpgBoxLP LtightCal bars7).m (buildCpgBoxLP LtightCal bars7).n
      (buildCpgBoxLP LtightCal bars7).A (buildCpgBoxLP LtightCal bars7).b tightBoxRay = true := by
  decide +kernel
theorem tightCal_no_box_blend : ∀ x : Vec, ¬ CpgBoxEndpoints LtightCal (cpgBlendOf bars7 x) :=
  cpgBoxLP_farkas_sound tightCal_box_ray_checks
theorem tightCal_slab_optimal : checkCpgSlabOptimal LtightCal bars7 tightCert = true := by
  decide +kernel
theorem tightCal_slab_value : tightCert.primalObj = @@tight_obj@@ := by decide +kernel
theorem tightCal_slab_verified :
    evaluateCpg LtightCal (cpgBlendOf bars7 (Vec.ofList tightCert.primal)) = .verified := by
  decide +kernel

/-! ## 500 kg batch scale -/

/-- Weighed continuous optimum: $@@scale_float@@/kg. -/
def scaleCert : PrimalDualCert := @@scale@@

theorem scale_optimal : checkCpgScaleOptimal Lcpg bars7 defaultCpgScale scaleCert = true := by
  decide +kernel
theorem scale_value : scaleCert.primalObj = @@scale_obj@@ := by decide +kernel
/-- Exact weighing domain: `x j ≥ τ j` on all seven bins (P5-03). -/
theorem scale_exact_domain :
    allLt 7 (fun j => decide (Vec.ofList defaultCpgScale.taus j ≤ Vec.ofList scaleCert.primal j))
      = true := by
  decide +kernel

/-- Designated 500 kg batch sheet on the 0.1 kg grid (12,500 bars): $@@batch_float@@/kg. -/
def cpgBatchSheet : List Rat := @@sheet@@

theorem batch_verified :
    evaluateDesignatedCpgBatch Lcpg bars7 defaultCpgScale cpgBatchSheet = .verified := by
  decide +kernel
theorem batch_cost :
    vsum 7 (fun j => gRowOf (fun s => s.costPerKg) bars7 j * Vec.ofList cpgBatchSheet j) /
      vsum 7 (Vec.ofList cpgBatchSheet) = @@batch_cost@@ := by
  decide +kernel
theorem batch_exact_domain :
    allLt 7 (fun j => decide (defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus j ≤
      Vec.ofList cpgBatchSheet j)) = true := by
  decide +kernel

/-- **Batch soundness.** Every weighing within ±0.5 kg (bins 0–5) / ±0.05 kg (sea salt) of the
    sheet, every residual-closed lot in its COA box and every admissible sodium content meet the
    modeled baseline. The binding margin is thin: the worst weighing below (`batchWorstMass`)
    gives `@@worst@@` g protein per 40 g bar against the Class II floor `16/5` g, a margin of
    `@@worst_margin@@` g ≈ 0.368 mg per bar, so delivery outside the declared box can fail.
    Out-of-box sensitivity: moving almond butter alone a further `23/475` kg ≈ 48.421 g below
    that vertex reaches exactly `16/5` g (48 g still passes, 49 g fails; Phase7Gate3
    `batch_protein_eq_23_475`). Homogeneous mixing, scale calibration, zero process loss and lab
    variance are trusted, not modeled. -/
theorem cpg_batch_sound :
    ∀ m : Vec, (∀ j < bars7.length, 0 ≤ m j ∧
        Vec.ofList cpgBatchSheet j - defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus j ≤ m j ∧
        m j ≤ Vec.ofList cpgBatchSheet j + defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus j) →
      CpgSlabCompliant Lcpg (cpgBlendOf bars7 (fun j => m j / vsum bars7.length m)) :=
  (checkDesignatedCpgBatch_sound (evaluateDesignatedCpgBatch_verified_sound batch_verified)).2.2.2.2.2.2

/-- The worst protein weighing (a vertex of the ±B τ box). -/
def batchWorstMass : List Rat := @@worst_m@@

theorem batch_worst_inside :
    allLt 7 (fun j => decide (qabs (Vec.ofList batchWorstMass j - Vec.ofList cpgBatchSheet j) ≤
      defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus j)) = true := by
  decide +kernel
theorem batch_worst_protein :
    40 * (vsum 7 (fun j => gRowOf (fun s => cpgProteinK.gSlabLower s) bars7 j *
      Vec.ofList batchWorstMass j) / vsum 7 (Vec.ofList batchWorstMass)) = @@worst@@ := by
  decide +kernel
theorem batch_protein_margin : (@@worst@@ : Rat) - 16/5 = @@worst_margin@@ := by decide +kernel

/-! ## Frozen batch sheet (Tier 3): bound to `Lcpg`, `bars7`, `defaultCpgScale` -/

/-- Tier 3: certifies **any** valid 0.1 kg-grid 500 kg batch sheet over the frozen ingredients
    `bars7`, with `Lcpg` and `defaultCpgScale`; it is not equality to the single vector
    `cpgBatchSheet`. Ingredient identity behind `bars7` remains a trusted input. -/
def checkFrozenCpgBatchSheet (masses : List Rat) : Bool :=
  decide (masses.length = 7) && checkDesignatedCpgBatch Lcpg bars7 defaultCpgScale masses

/-- Verdict form of `checkFrozenCpgBatchSheet` (any valid sheet over `bars7`, not one vector). -/
def evaluateFrozenCpgBatchSheet (masses : List Rat) : Verdict :=
  evaluateDesignatedCpgBatch Lcpg bars7 defaultCpgScale masses

theorem frozen_cpg_batch_verified : evaluateFrozenCpgBatchSheet cpgBatchSheet = .verified := by
  decide +kernel

theorem checkFrozenCpgBatchSheet_sound {masses : List Rat}
    (h : checkFrozenCpgBatchSheet masses = true) :
    masses.length = 7 ∧ checkCpgOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < bars7.length, 0 ≤ m j ∧
        Vec.ofList masses j - defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus j) →
      CpgSlabCompliant Lcpg (cpgBlendOf bars7 (fun j => m j / vsum bars7.length m)) := by
  simp only [checkFrozenCpgBatchSheet, Bool.and_eq_true, decide_eq_true_eq] at h
  have s := checkDesignatedCpgBatch_sound h.2
  exact ⟨h.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩

theorem evaluateFrozenCpgBatchSheet_verified_sound {masses : List Rat}
    (h : evaluateFrozenCpgBatchSheet masses = .verified) : checkFrozenCpgBatchSheet masses = true := by
  have hc := evaluateDesignatedCpgBatch_verified_sound h
  simp only [checkFrozenCpgBatchSheet, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checkDesignatedCpgBatch_length hc, hc⟩

/-! ## Case B1: the High Fiber rounding trap -/

/-- **Diagnostic LP toggle only.** Fiber declared as 0 g so only the 101.54(b) High Fiber row
    binds; this is not a truthful 0 g label (`checkCpgRepRounding` rejects it, Phase7Gate3
    `caseB1_rep_rounding_false`). -/
def LcaseB1 : CpgLimits := { Lcpg with label := { Lcpg.label with declFiber := 0 } }
/-- Nominal optimum under `LcaseB1`: $@@b1_float@@/kg. -/
def caseB1Cert : PrimalDualCert := @@b1@@

theorem caseB1_optimal :
    checkCpgSlabOptimal LcaseB1 (nominalCpgIngredients bars7 nomsCpg) caseB1Cert = true := by
  decide +kernel
theorem caseB1_value : caseB1Cert.primalObj = @@b1_obj@@ := by decide +kernel
/-- Nominal fiber is exactly the 5.6 g High Fiber threshold. -/
theorem caseB1_fiber :
    40 * gLinSum (fun s => cpgFiberK.gSlabLower s)
      (cpgBlendOf (nominalCpgIngredients bars7 nomsCpg) (Vec.ofList caseB1Cert.primal)) =
      @@b1_fiber@@ := by
  decide +kernel
/-- 5.6 g rounds to the nearest gram, 6 g (101.9(c)(6)); 5.6 g itself is not on the grid. -/
theorem caseB1_rounds_to_six :
    (11/2 : Rat) ≤ @@b1_fiber@@ ∧ (@@b1_fiber@@ : Rat) < 13/2 ∧ cpgGramOnGrid 6 = true ∧
      cpgGramOnGrid @@b1_fiber@@ = false := by
  decide +kernel
/-- Declared at 6 g, the same nominal bar fails Class I (101.9(g)(4)(i)) even at nominal. -/
theorem caseB1_classI_fails :
    evaluateFrozenCpgBenchmark
      (cpgBlendOf (nominalCpgIngredients bars7 nomsCpg) (Vec.ofList caseB1Cert.primal)) =
      .indeterminate := by
  decide +kernel

/-! ## Case B2: the nominal optimum fails on an admissible adverse lot -/

/-- Residual-closed lots at minimum dietary fiber in every COA box (sodium at its floor). -/
def caseB2Lots : List CpgNom := [@@lots@@]

theorem caseB2_lots_admissible : checkNominalCpgInSlab bars7 caseB2Lots = true := by
  decide +kernel
theorem caseB2_fiber :
    40 * gRealSum cpgFiberK (cpgBlendOf bars7 (Vec.ofList nominalCert.primal))
      (caseB2Lots.map (·.comp)) = @@b2_fiber@@ := by
  decide +kernel
theorem caseB2_below_claims : (@@b2_fiber@@ : Rat) < 28/5 ∧ (@@b2_fiber@@ : Rat) < 6 := by
  decide +kernel
theorem caseB2_not_compliant :
    ¬ CpgCompliant Lcpg (cpgBlendOf bars7 (Vec.ofList nominalCert.primal))
      (caseB2Lots.map (·.comp)) (caseB2Lots.map (·.sodium)) := by
  intro h
  have hf := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e := caseB2_fiber
  have c : Lcpg.label.declFiber / Lcpg.label.servingG = 3/20 := by decide +kernel
  rw [c] at hf
  have := caseB2_below_claims.2
  grind
/-- The slab optimum's worst-case fiber is exactly the 6 g declaration. -/
theorem caseB2_slab_fiber :
    40 * gLinSum (fun s => cpgFiberK.gSlabLower s) slabBlend = @@slab_fiber@@ := by
  decide +kernel

/-! ## Case C: @@c_cal@@ kcal is infeasible -/

def LcaseC : CpgLimits := { Lcpg with label := { Lcpg.label with declCalories := @@c_cal@@ } }
def caseCRay : FarkasCert := ⟨@@c_ray@@⟩

theorem caseC_ray_checks :
    checkFarkasIneq (buildCpgSlabLP LcaseC bars7).m (buildCpgSlabLP LcaseC bars7).n
      (buildCpgSlabLP LcaseC bars7).A (buildCpgSlabLP LcaseC bars7).b caseCRay = true := by
  decide +kernel
theorem caseC_no_blend : ∀ x : Vec, ¬ CpgSlabEndpoints LcaseC (cpgBlendOf bars7 x) :=
  cpgSlabLP_farkas_sound caseC_ray_checks
theorem caseC_verdict :
    evaluateCpgWithFarkas LcaseC bars7 [1, 0, 0, 0, 0, 0, 0] caseCRay = .infeasible := by
  decide +kernel

/-! ## Case D: claim and disclosure rejections -/

/-- High fat and high salt. -/
def caseD1 : List Rat := @@d1@@
/-- High fat only (disclosure-free fat claim and 120% fat cap). -/
def caseD2 : List Rat := @@d2@@

theorem caseD1_failed_rows :
    (List.range 20).filter (fun i => !decide ((buildCpgSlabLP Lcpg bars7).b i ≤
      mulVec (buildCpgSlabLP Lcpg bars7).A 7 (Vec.ofList caseD1) i)) = @@d1_failed@@ := by
  decide +kernel
theorem caseD2_failed_rows :
    (List.range 20).filter (fun i => !decide ((buildCpgSlabLP Lcpg bars7).b i ≤
      mulVec (buildCpgSlabLP Lcpg bars7).A 7 (Vec.ofList caseD2) i)) = @@d2_failed@@ := by
  decide +kernel
theorem caseD1_rejected : evaluateFrozenCpgBenchmark (cpgBlendOf bars7 (Vec.ofList caseD1)) =
    .indeterminate := by decide +kernel
theorem caseD2_rejected : evaluateFrozenCpgBenchmark (cpgBlendOf bars7 (Vec.ofList caseD2)) =
    .indeterminate := by decide +kernel

end RobustFormulation.Phase7Witnesses
"""


# ---------------------------------------------------------------------------
# Phase 8: Biosecurity supply-shock ration and mycotoxin defense (SPEC.md §11, Option 8A)
# ---------------------------------------------------------------------------

BIO_CSV = Path("data/biosecurity_ration_stocks.csv")
#: The five slab coordinates (Lean `BioComp` order).
BIO_PROX = ("fat", "protein", "avail_carb", "fiber", "moisture")
#: The four trace attributes outside the slab (Lean `lysine vitA aflatoxin don`).
BIO_TRACES = ("lysine", "vit_a", "aflatoxin", "don")
BIO_HEADERS = ("commodity", "role",
               *(f"{f}_{k}" for f in BIO_PROX + ("residual",) + BIO_TRACES
                 for k in ("nom", "min", "max")), "cost_per_kg")
#: CSV role spelling -> Lean `BioRole` constructor (read-only).
BIO_ROLES = MappingProxyType({"cereal_wheat": "cerealWheat", "cereal_maize": "cerealMaize",
                              "legume_pulse": "legumePulse", "oil_fortified": "oilFortified",
                              "sugar_staple": "sugarStaple", "premix_fortif": "premixFortif",
                              "resilient_protein": "resilientProtein"})
#: Canonical designated bin assignment (Lean `canonicalBioRoles`).
CANONICAL_BIO_ROLES = ("cereal_wheat", "cereal_maize", "legume_pulse", "oil_fortified",
                       "sugar_staple", "premix_fortif", "resilient_protein")
#: Per-lot CSV contract ceilings (Layer-1 quarantine at the defaults; ppb).
BIO_CSV_MAX_AFLATOXIN = Fraction(20)
BIO_CSV_MAX_DON = Fraction(1000)


@dataclass(frozen=True)
class BioCommodity:
    """Mirror of Lean `BioCommodity` plus the CSV nominals. Manual `__slots__` (Python 3.9 has
    no `slots=True`): no live `__dict__`, so `vars()` raises `TypeError`."""

    __slots__ = ("name", "role", "comp", "residual", "traces", "cost", "nominal", "residual_nom",
                 "trace_nom")
    name: str
    role: str  # CSV role spelling
    comp: tuple  # five (lo, hi) proximate intervals, BIO_PROX order
    residual: tuple[Fraction, Fraction]
    traces: tuple  # four (lo, hi) trace intervals, BIO_TRACES order
    cost: Fraction
    nominal: tuple  # five nominal fractions
    residual_nom: Fraction
    trace_nom: tuple  # four nominal trace concentrations


@dataclass(frozen=True)
class BioLimits:
    """Mirror of Lean `BioLimits` (per person-day). Manual `__slots__`."""

    __slots__ = ("min_ration_kg", "max_ration_kg", "min_kcal", "min_prot_share", "min_fat_share",
                 "min_lysine_g", "min_vit_a_ug", "max_vit_a_ug", "max_don_ug", "max_moisture",
                 "max_sugar_kg", "max_lot_aflatoxin_ppb", "max_lot_don_ppb")
    min_ration_kg: Fraction
    max_ration_kg: Fraction
    min_kcal: Fraction
    min_prot_share: Fraction
    min_fat_share: Fraction
    min_lysine_g: Fraction
    min_vit_a_ug: Fraction
    max_vit_a_ug: Fraction
    max_don_ug: Fraction
    max_moisture: Fraction
    max_sugar_kg: Fraction
    max_lot_aflatoxin_ppb: Fraction
    max_lot_don_ppb: Fraction


@dataclass(frozen=True)
class BioDepotSpec:
    """Mirror of Lean `BioDepotSpec`: person-days per batch and per-position tolerances
    (kg/person-day). Manual `__slots__`."""

    __slots__ = ("batch_persons", "taus")
    batch_persons: Fraction
    taus: tuple


#: Mirror of Lean `defaultBioLimits`: the historical 500 µg RAE / Sphere 2011 house profile
#: (WHO/FAO/UNU 2007, NASEM 2001, WHO 2015, FDA CPG 555.400, FDA 2010 DON advisory, JECFA 2010).
#: The Sphere Handbook 2018 profile (550 µg) is `SPHERE_2018_BIO_LIMITS` (Gate 3 `P8-01` Option C).
DEFAULT_BIO_LIMITS = BioLimits(Fraction(1, 4), Fraction(13, 20), Fraction(2100), Fraction(1, 10),
                               Fraction(17, 100), Fraction(9, 5), Fraction(500), Fraction(3000),
                               Fraction(60), Fraction(3, 25), Fraction(1, 20), Fraction(20),
                               Fraction(1000))
BASELINE_CAPS = (Fraction(7, 20), Fraction(7, 20), Fraction(3, 20), Fraction(2, 25), Fraction(1, 20),
                 Fraction(1, 100), Fraction(0))
SHOCK_CAPS = (Fraction(7, 20), Fraction(7, 20), Fraction(0), Fraction(2, 25), Fraction(1, 20),
              Fraction(1, 100), Fraction(0))
RESCUE_CAPS = (Fraction(7, 20), Fraction(7, 20), Fraction(0), Fraction(2, 25), Fraction(1, 20),
               Fraction(1, 100), Fraction(3, 50))
#: 1,000-person-day depot: ±1 kg sacks, ±0.2 kg oil, ±0.02 kg premix, closed sugar / protein.
DEFAULT_BIO_DEPOT = BioDepotSpec(Fraction(1000), (Fraction(1, 1000), Fraction(1, 1000),
                                                  Fraction(1, 1000), Fraction(1, 5000), Fraction(0),
                                                  Fraction(1, 50000), Fraction(0)))
#: Designated 1,000-person-day depot sheet on the 0.1 kg grid (kg; SPEC.md §11.4).
BIO_DEPOT_SHEET = (Fraction(51), Fraction(349), Fraction(688, 5), Fraction(95, 2), Fraction(0),
                   Fraction(8, 5), Fraction(0))
#: Mirror of Lean `sphere2018BioLimits`: `DEFAULT_BIO_LIMITS` with vitamin A min 550 µg RAE
#: (Sphere Handbook 2018, Appendix 6, p. 260).
SPHERE_2018_BIO_LIMITS = replace(DEFAULT_BIO_LIMITS, min_vit_a_ug=Fraction(550))
#: Designated Sphere 2018 depot sheet on the 0.1 kg grid (kg; SPEC.md §11.5).
SPHERE_2018_DEPOT_SHEET = (Fraction(51), Fraction(349), Fraction(1377, 10), Fraction(237, 5),
                           Fraction(0), Fraction(19, 10), Fraction(0))
#: Tight airlift ceiling (kg/person-day).
TIGHT_BIO_MAX_KG = Fraction(14, 25)
#: Case D1 adulterated cornmeal (aflatoxin interval, ppb) and rations (kg/person-day).
CASE_D1_AFLATOXIN = (Fraction(3), Fraction(35))
CASE_D_BIO = (
    (Fraction(1, 10), Fraction(1, 4), Fraction(3, 20), Fraction(1, 20), Fraction(0),
     Fraction(1, 500), Fraction(0)),
    (Fraction(3, 10), Fraction(3, 20), Fraction(1, 50), Fraction(1, 25), Fraction(1, 25),
     Fraction(1, 100), Fraction(0)),
    (Fraction(3, 20), Fraction(1, 4), Fraction(13, 100), Fraction(1, 20), Fraction(0),
     Fraction(1, 500), Fraction(0)),
)
#: Compact Shock S1 pure-lysine ray (18 rows; rows 5, 11, 12, 13, 17).
COMPACT_SHOCK_RAY = tuple(Fraction(v) for v in (0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, Fraction(12, 5),
                                                Fraction(9, 5), 15, 0, 0, 0, 36))
#: Linear functionals on the five coordinates (Lean `bKcalK`, `bMoistureK`), read-only tuples.
BIO_K = MappingProxyType({
    "kcal": (Fraction(9000), Fraction(4000), Fraction(4000), Fraction(0), Fraction(0)),
    "protein": (Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
    "fat": (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    "moisture": (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
})


def bio_prot_share_k(p) -> tuple:
    """Lean `bProtShareK p`: `k · c = 4000 prot - p · kcal` (100x the spec's `[-9, 36, -4]`)."""
    p = Fraction(p)
    return (-9000 * p, 4000 * (1 - p), -4000 * p, Fraction(0), Fraction(0))


def bio_fat_share_k(f) -> tuple:
    """Lean `bFatShareK f`: `k · c = 9000 fat - f · kcal` (10x the spec's `[747, -68, -68]`)."""
    f = Fraction(f)
    return (9000 * (1 - f), -4000 * f, -4000 * f, Fraction(0), Fraction(0))


def bio_kcal_k_with(fib) -> tuple:
    """Lean `bKcalKWith fib` (Gate 3 `P8-02a`): fiber counted at `fib` kcal/kg."""
    return (Fraction(9000), Fraction(4000), Fraction(4000), Fraction(fib), Fraction(0))


def bio_prot_share_k_with(p, fib) -> tuple:
    """Lean `bProtShareKWith p fib`."""
    p, fib = Fraction(p), Fraction(fib)
    return (-9000 * p, 4000 * (1 - p), -4000 * p, -fib * p, Fraction(0))


def bio_fat_share_k_with(f, fib) -> tuple:
    """Lean `bFatShareKWith f fib`."""
    f, fib = Fraction(f), Fraction(fib)
    return (9000 * (1 - f), -4000 * f, -4000 * f, -fib * f, Fraction(0))


#: Frozen benchmark stocks (Lean `Phase8Witnesses.stocks7`), snapshot of
#: data/biosecurity_ration_stocks.csv; `check_frozen_bio_depot_sheet` accepts only these (Tier 3).
FROZEN_BIO_STOCKS = (
    BioCommodity("wheat_flour", "cereal_wheat",
                 ((Fraction(3, 250), Fraction(1, 40)),
                  (Fraction(1, 10), Fraction(7, 50)),
                  (Fraction(5, 8), Fraction(29, 40)),
                  (Fraction(19, 500), Fraction(17, 250)),
                  (Fraction(19, 200), Fraction(27, 200))),
                 (Fraction(1, 100), Fraction(1, 50)),
                 ((Fraction(12, 5), Fraction(18, 5)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(5)),
                  (Fraction(100), Fraction(280))),
                 Fraction(11, 20),
                 (Fraction(9, 500), Fraction(3, 25), Fraction(17, 25), Fraction(13, 250), Fraction(23, 200)),
                 Fraction(3, 200),
                 (Fraction(3), Fraction(0), Fraction(2), Fraction(160))),
    BioCommodity("cornmeal", "cereal_maize",
                 ((Fraction(13, 500), Fraction(23, 500)),
                  (Fraction(17, 250), Fraction(12, 125)),
                  (Fraction(16, 25), Fraction(37, 50)),
                  (Fraction(6, 125), Fraction(41, 500)),
                  (Fraction(9, 100), Fraction(13, 100))),
                 (Fraction(1, 125), Fraction(2, 125)),
                 ((Fraction(9, 5), Fraction(27, 10)),
                  (Fraction(60), Fraction(150)),
                  (Fraction(3), Fraction(15)),
                  (Fraction(20), Fraction(110))),
                 Fraction(21, 50),
                 (Fraction(9, 250), Fraction(41, 500), Fraction(139, 200), Fraction(13, 200), Fraction(11, 100)),
                 Fraction(3, 250),
                 (Fraction(11, 5), Fraction(100), Fraction(8), Fraction(60))),
    BioCommodity("dried_lentils", "legume_pulse",
                 ((Fraction(1, 125), Fraction(9, 500)),
                  (Fraction(43, 200), Fraction(11, 40)),
                  (Fraction(91, 200), Fraction(111, 200)),
                  (Fraction(11, 125), Fraction(16, 125)),
                  (Fraction(17, 200), Fraction(3, 25))),
                 (Fraction(11, 500), Fraction(17, 500)),
                 ((Fraction(15), Fraction(20)),
                  (Fraction(0), Fraction(40)),
                  (Fraction(0), Fraction(5)),
                  (Fraction(0), Fraction(50))),
                 Fraction(5, 4),
                 (Fraction(3, 250), Fraction(49, 200), Fraction(101, 200), Fraction(27, 250), Fraction(51, 500)),
                 Fraction(7, 250),
                 (Fraction(35, 2), Fraction(20), Fraction(2), Fraction(20))),
    BioCommodity("fortified_veg_oil", "oil_fortified",
                 ((Fraction(99, 100), Fraction(499, 500)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(1, 1000), Fraction(1, 125))),
                 (Fraction(0), Fraction(1, 500)),
                 ((Fraction(0), Fraction(0)),
                  (Fraction(5000), Fraction(12000)),
                  (Fraction(0), Fraction(1)),
                  (Fraction(0), Fraction(0))),
                 Fraction(33, 20),
                 (Fraction(249, 250), Fraction(0), Fraction(0), Fraction(0), Fraction(3, 1000)),
                 Fraction(1, 1000),
                 (Fraction(0), Fraction(9000), Fraction(0), Fraction(0))),
    BioCommodity("refined_sugar", "sugar_staple",
                 ((Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(124, 125), Fraction(499, 500)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(1, 1000), Fraction(3, 500))),
                 (Fraction(0), Fraction(1, 500)),
                 ((Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(0))),
                 Fraction(39, 50),
                 (Fraction(0), Fraction(0), Fraction(249, 250), Fraction(0), Fraction(3, 1000)),
                 Fraction(1, 1000),
                 (Fraction(0), Fraction(0), Fraction(0), Fraction(0))),
    BioCommodity("micronutrient_premix", "premix_fortif",
                 ((Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(21, 50), Fraction(12, 25)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(7, 200), Fraction(13, 200))),
                 (Fraction(47, 100), Fraction(53, 100)),
                 ((Fraction(0), Fraction(0)),
                  (Fraction(160000), Fraction(280000)),
                  (Fraction(0), Fraction(2)),
                  (Fraction(0), Fraction(0))),
                 Fraction(18),
                 (Fraction(0), Fraction(0), Fraction(9, 20), Fraction(0), Fraction(1, 20)),
                 Fraction(1, 2),
                 (Fraction(0), Fraction(220000), Fraction(0), Fraction(0))),
    BioCommodity("microbial_protein", "resilient_protein",
                 ((Fraction(9, 200), Fraction(3, 40)),
                  (Fraction(29, 50), Fraction(33, 50)),
                  (Fraction(11, 100), Fraction(17, 100)),
                  (Fraction(9, 200), Fraction(3, 40)),
                  (Fraction(9, 200), Fraction(3, 40))),
                 (Fraction(1, 20), Fraction(7, 100)),
                 ((Fraction(36), Fraction(44)),
                  (Fraction(0), Fraction(0)),
                  (Fraction(0), Fraction(1)),
                  (Fraction(0), Fraction(0))),
                 Fraction(24, 5),
                 (Fraction(3, 50), Fraction(31, 50), Fraction(7, 50), Fraction(3, 50), Fraction(3, 50)),
                 Fraction(3, 50),
                 (Fraction(40), Fraction(0), Fraction(0), Fraction(0))),
)


def validate_bio_csv(csv_path: Path) -> list[dict[str, str]]:
    """Biosecurity CSV contract: exact header columns (`BIO_HEADERS` plus an optional `notes`),
    no surplus cells, clean identifiers (non-empty, unpadded, no quotes, backslashes or Unicode
    control / format characters, not invisible or separator-only, distinct after NFC), known
    roles, `0 <= min <= nom <= max <= 1` on the five proximate fractions and the residual,
    `0 <= min <= nom <= max` on the four traces, cost >= 0, exact closure
    (five nominals + residual_nom == 1), lysine containment (lysine_max <= 1000 protein_min),
    Layer-1 quarantine (aflatoxin_max <= 20 ppb, don_max <= 1000 ppb) and a non-empty slab.
    Every number becomes an exact `Fraction` before any comparison or sum.

    Identifier boundary: this ingestion enforces full Unicode hygiene, whereas Lean
    `bioTrimName` only trims ASCII `Char.isWhitespace` so that it reduces in the kernel."""
    if not csv_path.exists():
        raise FileNotFoundError(f"Biosecurity CSV not found: {csv_path}")
    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        header = next(csv.reader(handle), None)
    if not header:
        raise ValueError(f"Biosecurity CSV has no header row: {csv_path}")
    names = [h.strip() for h in header]
    if names != header or len(set(names)) != len(names) or any(not h for h in names):
        raise ValueError(f"Biosecurity CSV header has blank, duplicate or padded columns: {csv_path}")
    missing = [h for h in BIO_HEADERS if h not in names]
    if missing:
        raise ValueError(f"Biosecurity CSV header is missing column(s) {missing}: {csv_path}")
    extra = [h for h in names if h not in BIO_HEADERS and h != "notes"]
    if extra:
        raise ValueError(f"Biosecurity CSV header has unknown column(s) {extra}: {csv_path}")
    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle))
    errors, seen = [], {}
    if not rows:
        errors.append("no commodity rows")
    for idx, row in enumerate(rows, start=2):
        if None in row:
            errors.append(f"Row {idx}: surplus data cell(s) beyond the header")
            continue
        raw_name = row.get("commodity") or ""
        name = raw_name.strip()
        key = unicodedata.normalize("NFC", name)
        if not name:
            errors.append(f"Row {idx}: empty commodity name")
        elif raw_name != name:
            errors.append(f"Row {idx} ({name!r}): leading or trailing whitespace in name")
        elif any(ch in '"\\' or unicodedata.category(ch) in ("Cc", "Cf") for ch in name):
            errors.append(f"Row {idx} ({name!r}): quote, backslash, control or format character in name")
        elif all(unicodedata.category(ch)[0] in ("C", "Z", "M") for ch in name):
            # Gate 3 `P8-11`: combining-only names (e.g. U+FE0F, U+0301) render as nothing.
            errors.append(f"Row {idx} ({name!r}): invisible, separator- or combining-only name")
        elif unicodedata.category(name[0])[0] == "M":
            errors.append(f"Row {idx} ({name!r}): name starts with a combining mark")
        elif key in seen:
            errors.append(f"Row {idx} ({name!r}): duplicate commodity name (first on row {seen[key]})")
        else:
            seen[key] = idx
        if (row.get("role") or "").strip() not in BIO_ROLES:
            errors.append(f"Row {idx} ({name}): unknown role {row.get('role')!r}")
        try:
            vals = {f: tuple(Fraction(parse_decimal(row.get(f"{f}_{k}")))
                             for k in ("min", "nom", "max"))
                    for f in BIO_PROX + ("residual",) + BIO_TRACES}
            cost = Fraction(parse_decimal(row.get("cost_per_kg")))
        except ValueError as exc:
            errors.append(f"Row {idx} ({name}): {exc}")
            continue
        for f in BIO_PROX + ("residual",):
            lo, nom, hi = vals[f]
            if not (0 <= lo <= nom <= hi <= 1):
                errors.append(f"Row {idx} ({name}) {f}: invalid bounds [{lo}, {nom}, {hi}]")
        for f in BIO_TRACES:
            lo, nom, hi = vals[f]
            if not (0 <= lo <= nom <= hi):
                errors.append(f"Row {idx} ({name}) {f}: invalid trace bounds [{lo}, {nom}, {hi}]")
        if cost < 0:
            errors.append(f"Row {idx} ({name}): negative cost")
        if sum((vals[f][1] for f in BIO_PROX), Fraction(0)) + vals["residual"][1] != 1:
            errors.append(f"Row {idx} ({name}): five nominal fractions + residual_nom != 1")
        if vals["lysine"][2] > 1000 * vals["protein"][0]:
            errors.append(f"Row {idx} ({name}): lysine_max > 1000 * protein_min")
        if vals["aflatoxin"][2] > BIO_CSV_MAX_AFLATOXIN:
            errors.append(f"Row {idx} ({name}): aflatoxin_max > 20 ppb (Layer-1 quarantine)")
        if vals["don"][2] > BIO_CSV_MAX_DON:
            errors.append(f"Row {idx} ({name}): don_max > 1000 ppb (Layer-1 quarantine)")
        s_lo, s_hi = 1 - vals["residual"][2], 1 - vals["residual"][0]
        lo_sum = sum((vals[f][0] for f in BIO_PROX), Fraction(0))
        hi_sum = sum((vals[f][2] for f in BIO_PROX), Fraction(0))
        if not (s_lo <= s_hi and lo_sum <= s_hi and s_lo <= hi_sum):
            errors.append(f"Row {idx} ({name}): empty proximate slab")
    if errors:
        raise ValueError("Biosecurity CSV validation failed:\n  " + "\n  ".join(errors))
    return rows


def load_bio_stocks(csv_path: Path) -> list[BioCommodity]:
    out = []
    for r in validate_bio_csv(csv_path):
        def num(key):
            return Fraction(parse_decimal(r[key]))

        def iv(f):
            return (num(f"{f}_min"), num(f"{f}_max"))
        out.append(BioCommodity(r["commodity"], r["role"].strip(), tuple(iv(f) for f in BIO_PROX),
                                iv("residual"), tuple(iv(f) for f in BIO_TRACES),
                                num("cost_per_kg"), tuple(num(f"{f}_nom") for f in BIO_PROX),
                                num("residual_nom"), tuple(num(f"{f}_nom") for f in BIO_TRACES)))
    return out


def bio_interval_valid(iv) -> bool:
    """A two-element interval `lo <= hi` of rationals; never raises on a wrong arity or type."""
    return (isinstance(iv, (tuple, list)) and len(iv) == 2
            and all(isinstance(v, (Fraction, int)) for v in iv) and iv[0] <= iv[1])


def bio_commodity_shape_valid(s) -> bool:
    """Structural guard: a `BioCommodity` with a known role, exactly five two-ended proximate
    intervals, a two-ended residual and exactly four two-ended trace intervals. Lean's five-field
    `BioComp` has no sixth (or missing fifth) coordinate, so Python never truncates with `zip`."""
    return (isinstance(s, BioCommodity) and isinstance(s.name, str) and isinstance(s.role, str)
            and s.role in BIO_ROLES
            and isinstance(s.comp, (tuple, list)) and len(s.comp) == 5
            and all(bio_interval_valid(iv) for iv in s.comp)
            and bio_interval_valid(s.residual)
            and isinstance(s.traces, (tuple, list)) and len(s.traces) == 4
            and all(bio_interval_valid(iv) for iv in s.traces)
            and isinstance(s.cost, (Fraction, int)))


def bio_slab(s: BioCommodity):
    """(lo, hi, sumLo, sumHi) of Lean `BioCommodity.toSlabBox`. Raises ValueError unless there
    are exactly five coordinates and every interval has two ends."""
    comp = s.comp
    if not isinstance(comp, (tuple, list)) or len(comp) != 5:
        raise ValueError(f"commodity {s.name!r} must have exactly 5 proximate intervals")
    for iv in (*comp, s.residual):
        if not isinstance(iv, (tuple, list)) or len(iv) != 2:
            raise ValueError(f"commodity {s.name!r} has an interval without two ends")
    return ([iv[0] for iv in comp], [iv[1] for iv in comp], 1 - s.residual[1], 1 - s.residual[0])


def bio_coeff(k) -> list:
    """A five-coordinate linear functional; raises ValueError on any other length."""
    k = list(k)
    if len(k) != 5:
        raise ValueError(f"biosecurity functional must have 5 coefficients, got {len(k)}")
    return k


def b_slab_upper(k, s: BioCommodity) -> Fraction:
    k = bio_coeff(k)
    lo, hi, s_lo, s_hi = bio_slab(s)
    return slab_upper_vec(k, lo, hi, s_lo, s_hi)


def b_slab_lower(k, s: BioCommodity) -> Fraction:
    return -b_slab_upper([-v for v in bio_coeff(k)], s)


def b_box_upper(k, s: BioCommodity) -> Fraction:
    k = bio_coeff(k)
    lo, hi, _, _ = bio_slab(s)
    return box_upper(k, lo, hi)


def b_box_lower(k, s: BioCommodity) -> Fraction:
    return -b_box_upper([-v for v in bio_coeff(k)], s)


def bio_limits_valid(lim: BioLimits) -> bool:
    """Lean `checkBioLimitsValid`."""
    return (0 < lim.min_ration_kg <= lim.max_ration_kg and lim.min_kcal >= 0
            and 0 <= lim.min_prot_share <= 1 and 0 <= lim.min_fat_share <= 1
            and lim.min_lysine_g >= 0 and 0 <= lim.min_vit_a_ug <= lim.max_vit_a_ug
            and lim.max_don_ug >= 0 and 0 <= lim.max_moisture <= 1 and lim.max_sugar_kg >= 0
            and lim.max_lot_aflatoxin_ppb >= 0 and lim.max_lot_don_ppb >= 0)


def bio_trim(name: str) -> str:
    """Lean `bioTrimName`: strip `Char.isWhitespace` (space, tab, CR, LF) at both ends."""
    return name.strip(DAIRY_WS)


def bio_line_valid(lim: BioLimits, s) -> bool:
    """Lean `checkBioCommodityValid` (Layer-1 quarantine included; weight sign is checked on the
    ration). Returns False, never raises, on a malformed shape."""
    if not bio_commodity_shape_valid(s):
        return False
    lo, hi, s_lo, s_hi = bio_slab(s)
    lys, vit_a, afl, don = s.traces
    return (bool(bio_trim(s.name)) and s.cost >= 0
            and all(unit_interval(iv) for iv in (*s.comp, s.residual))
            and all(0 <= iv[0] <= iv[1] for iv in s.traces)
            and lys[1] <= 1000 * s.comp[1][0]
            and afl[1] <= lim.max_lot_aflatoxin_ppb and don[1] <= lim.max_lot_don_ppb
            and all(a <= b for a, b in zip(lo, hi)) and s_lo <= s_hi
            and sum(lo, Fraction(0)) <= s_hi and s_lo <= sum(hi, Fraction(0)))


def _bio_seq(x, label: str) -> tuple:
    """Materialize a Phase 8 sequence argument exactly once (Gate 3 `P8-04` / `P8-G01`).

    Lists, tuples, generators and single-use iterators all become the same tuple, so no entry
    point re-reads a consumed iterator. `str` / `bytes` and non-iterables raise ValueError."""
    if x is None or isinstance(x, (str, bytes, bytearray)):
        raise ValueError(f"{label} must be a sequence, not {type(x).__name__}")
    try:
        return tuple(x)
    except TypeError as exc:
        raise ValueError(f"{label} must be iterable, not {type(x).__name__}") from exc


def _bio_fracs(x, label: str) -> tuple:
    """`_bio_seq`, then every element as an exact `Fraction` (ValueError otherwise)."""
    vals = _bio_seq(x, label)
    try:
        return tuple(Fraction(v) for v in vals)
    except (TypeError, ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"{label} must contain rational numbers") from exc


def bio_duplicates_consistent(ss) -> bool:
    """Lean `checkBioDuplicatesConsistent`, on trimmed names."""
    ss = _bio_seq(ss, "stocks")

    def meta(s):
        return (s.role, s.comp, s.residual, s.traces, s.cost)
    return all(bio_trim(a.name) != bio_trim(b.name) or meta(a) == meta(b) for a in ss for b in ss)


def bio_stocks_valid(lim: BioLimits, caps, ss) -> bool:
    """Lean `checkBioStocksValid`; strict lengths so `zip` never truncates. Inputs are
    materialized once, so iterators behave exactly like lists."""
    ss, caps = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps")
    return (bio_limits_valid(lim) and len(caps) == len(ss) and all(c >= 0 for c in caps)
            and all(bio_line_valid(lim, s) for s in ss) and bio_duplicates_consistent(ss))


def require_bio_stocks(lim: BioLimits, caps, ss) -> None:
    ss, caps = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps")
    if not bio_stocks_valid(lim, caps, ss):
        raise ValueError("invalid biosecurity stocks (limits, caps, shape, quarantine, bounds, "
                         "duplicates or empty slab)")


def bio_rows(lim: BioLimits, caps, ss, box: bool = False):
    """Exact mirror of Lean `bioRow` / `bioBoxRow` (`11 + n` rows). Raises ValueError unless
    there is exactly one cap per stock: a short cap list is never zero-padded (Gate 3
    `P8-G01`)."""
    up, lo = (b_box_upper, b_box_lower) if box else (b_slab_upper, b_slab_lower)
    ss, caps = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps")
    if len(caps) != len(ss):
        raise ValueError(f"need one stock cap per stock: {len(caps)} caps for {len(ss)} stocks")
    n = len(ss)
    rows = [([Fraction(-1)] * n, -lim.max_ration_kg), ([Fraction(1)] * n, lim.min_ration_kg),
            ([lo(BIO_K["kcal"], s) for s in ss], lim.min_kcal),
            ([lo(bio_prot_share_k(lim.min_prot_share), s) for s in ss], Fraction(0)),
            ([lo(bio_fat_share_k(lim.min_fat_share), s) for s in ss], Fraction(0)),
            ([s.traces[0][0] for s in ss], lim.min_lysine_g),
            ([s.traces[1][0] for s in ss], lim.min_vit_a_ug),
            ([-s.traces[1][1] for s in ss], -lim.max_vit_a_ug),
            ([-s.traces[3][1] for s in ss], -lim.max_don_ug),
            ([lim.max_moisture - up(BIO_K["moisture"], s) for s in ss], Fraction(0)),
            ([Fraction(-1) if s.role == "sugar_staple" else Fraction(0) for s in ss],
             -lim.max_sugar_kg)]
    for j in range(n):
        rows.append(([Fraction(-1) if i == j else Fraction(0) for i in range(n)], -caps[j]))
    return rows


def build_bio_lp(lim: BioLimits, caps, ss, box: bool = False, mass: bool = False) -> LP:
    """Lean `buildBioSlabLP` / `buildBioBoxLP` / `buildBioMassLP` (unit objective)."""
    ss, caps = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps")
    require_bio_stocks(lim, caps, ss)
    rows = bio_rows(lim, caps, ss, box)
    obj = [Fraction(1)] * len(ss) if mass else [s.cost for s in ss]
    return LP([r[0] for r in rows], [r[1] for r in rows], obj)


def nominal_bio(s: BioCommodity) -> BioCommodity:
    """Lean `nominalBioCommodity`: point boxes at the nominals, residual `1 - sum`, point traces.
    Raises ValueError unless there are five nominal fractions in [0, 1] with sum <= 1 and four
    non-negative trace nominals."""
    nom, tn = s.nominal, s.trace_nom
    if not (isinstance(nom, (tuple, list)) and len(nom) == 5):
        raise ValueError(f"commodity {s.name!r} must have exactly 5 nominal fractions")
    if any(not 0 <= Fraction(v) <= 1 for v in nom) or sum((Fraction(v) for v in nom), Fraction(0)) > 1:
        raise ValueError(f"commodity {s.name!r} has nominal fractions outside [0, 1] or sum > 1")
    if not (isinstance(tn, (tuple, list)) and len(tn) == 4) or any(Fraction(v) < 0 for v in tn):
        raise ValueError(f"commodity {s.name!r} must have four non-negative trace nominals")
    rn = 1 - sum((Fraction(v) for v in nom), Fraction(0))
    return replace(s, comp=tuple((Fraction(v), Fraction(v)) for v in nom), residual=(rn, rn),
                   traces=tuple((Fraction(v), Fraction(v)) for v in tn))


def evaluate_bio(lim: BioLimits, caps, ss, xs) -> str:
    """Mirror of Lean `evaluateBio` on `bioRationOf ss xs`: "invalid" / "verified" /
    "indeterminate". Inputs are materialized once and the rows are built once."""
    ss, caps, xs = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps"), _bio_fracs(xs, "amounts")
    if not (len(xs) == len(ss) and all(x >= 0 for x in xs) and bio_stocks_valid(lim, caps, ss)):
        return "invalid"
    rows = bio_rows(lim, caps, ss)
    lhs = mat_vec([r[0] for r in rows], list(xs))
    ok = all(v >= r[1] for v, r in zip(lhs, rows))
    return "verified" if ok else "indeterminate"


def bio_failed_rows(lim: BioLimits, caps, ss, xs, box: bool = False) -> list[int]:
    """Indices of the rows `xs` fails. Raises ValueError on invalid stocks or unless there is
    exactly one amount per stock (Gate 3 `P8-G01`: no length bypass)."""
    ss, caps, xs = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps"), _bio_fracs(xs, "amounts")
    require_bio_stocks(lim, caps, ss)
    if len(xs) != len(ss):
        raise ValueError(f"need one amount per stock: {len(xs)} amounts for {len(ss)} stocks")
    rows = bio_rows(lim, caps, ss, box)
    lhs = mat_vec([r[0] for r in rows], list(xs))
    return [i for i, (v, r) in enumerate(zip(lhs, rows)) if v < r[1]]


def bio_depot_valid(ss, depot: BioDepotSpec) -> bool:
    """Lean `checkBioDepotValid`."""
    ss, taus = _bio_seq(ss, "stocks"), depot.taus
    return (isinstance(taus, (tuple, list)) and Fraction(depot.batch_persons) > 0
            and len(taus) == len(ss) and all(Fraction(t) >= 0 for t in taus))


def build_bio_scale_lp(lim: BioLimits, caps, ss, depot: BioDepotSpec) -> LP:
    """Mirror of Lean `buildBioScaleLP`: every row shifted by `sum |A_ij| tau_j`; the cap row of
    a closed position (`tau = 0`) is raised to 0 when the shifted value is not positive. Raises
    ValueError on inputs `checkBioScaleOptimal` rejects."""
    ss, caps = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps")
    require_bio_stocks(lim, caps, ss)
    if not bio_depot_valid(ss, depot):
        raise ValueError("invalid depot spec (batch, tolerance count or sign)")
    taus = [Fraction(t) for t in depot.taus]
    out = []
    for i, (a, rhs) in enumerate(bio_rows(lim, caps, ss)):
        v = rhs + sum((qabs(aj) * t for aj, t in zip(a, taus)), Fraction(0))
        if i >= 11 and taus[i - 11] == 0 and v <= 0:
            v = Fraction(0)
        out.append((a, v))
    return LP([r[0] for r in out], [r[1] for r in out], [s.cost for s in ss])


def check_bio_scale_deployable(lim: BioLimits, caps, ss, depot: BioDepotSpec, xs) -> bool:
    """Side conditions of Lean `checkBioScaleDeployable` on a scale primal `xs` (optimality is
    checked in Lean): positive total, `tau_j <= x_j` and closed positions at zero (Gate 3
    `P8-06`)."""
    ss, xs = _bio_seq(ss, "stocks"), _bio_fracs(xs, "amounts")
    if not bio_depot_valid(ss, depot) or len(xs) != len(ss):
        return False
    taus = [Fraction(t) for t in depot.taus]
    return (sum(xs, Fraction(0)) > 0
            and all(t <= x and (t != 0 or x == 0) for t, x in zip(taus, xs)))


def bio_depot_inputs_valid(lim: BioLimits, caps, ss, depot: BioDepotSpec, masses) -> bool:
    """Lean `checkBioDepotInputsValid`: one mass per stock, valid stocks and depot, the exact
    non-negative MassBox (`P tau_j <= M_j`), closed bins (`tau_j = 0 -> M_j = 0`) and a positive
    batch total. Copies its inputs; caller lists are never mutated."""
    ss, caps, masses = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps"), _bio_fracs(masses, "masses")
    if len(masses) != len(ss) or not bio_stocks_valid(lim, caps, ss) or not bio_depot_valid(ss, depot):
        return False
    p, taus = Fraction(depot.batch_persons), [Fraction(t) for t in depot.taus]
    return (all(p * t <= m and (t != 0 or m == 0) for m, t in zip(masses, taus))
            and sum(masses, Fraction(0)) > 0)


def bio_depot_failures(lim: BioLimits, caps, ss, depot: BioDepotSpec, masses) -> list[int]:
    """Mirror of Lean `checkBioDepotRows`. Raises ValueError on malformed inputs."""
    ss, caps, masses = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps"), _bio_fracs(masses, "masses")
    if not bio_depot_inputs_valid(lim, caps, ss, depot, masses):
        raise ValueError("malformed depot batch inputs (see checkBioDepotInputsValid)")
    p, taus = Fraction(depot.batch_persons), [Fraction(t) for t in depot.taus]
    return [i for i, (a, rhs) in enumerate(bio_rows(lim, caps, ss))
            if sum((lower_term(aj, m / p - t, m / p + t) for aj, m, t in zip(a, masses, taus)),
                   Fraction(0)) < rhs]


def check_bio_depot_batch(lim: BioLimits, caps, ss, depot: BioDepotSpec, masses) -> bool:
    """Mirror of Lean `checkBioDepotBatch` (Tier 1, generic)."""
    ss, caps, masses = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps"), _bio_fracs(masses, "masses")
    if not bio_depot_inputs_valid(lim, caps, ss, depot, masses):
        return False
    return not bio_depot_failures(lim, caps, ss, depot, masses)


def bio_names_trimmed_distinct(ss) -> bool:
    """Lean `checkBioNamesTrimmedDistinct`."""
    ns = [bio_trim(s.name) for s in _bio_seq(ss, "stocks")]
    return all(ns) and len(set(ns)) == len(ns)


def _check_designated_depot(profile: BioLimits, lim: BioLimits, caps, ss, depot: BioDepotSpec,
                            masses) -> bool:
    ss, caps, masses = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps"), _bio_fracs(masses, "masses")
    return (lim == profile and caps == BASELINE_CAPS
            and depot == DEFAULT_BIO_DEPOT
            and all(bio_commodity_shape_valid(s) for s in ss)
            and tuple(s.role for s in ss) == CANONICAL_BIO_ROLES
            and bio_names_trimmed_distinct(ss)
            and all((m * 10).denominator == 1 for m in masses)
            and check_bio_depot_batch(lim, caps, ss, depot, masses))


def check_designated_bio_depot_batch(lim: BioLimits, caps, ss, depot: BioDepotSpec, masses) -> bool:
    """Mirror of Lean `checkDesignatedBioDepotBatch` (Tier 2): `DEFAULT_BIO_LIMITS`,
    `BASELINE_CAPS`, `DEFAULT_BIO_DEPOT`, canonical role order, distinct non-blank trimmed names,
    0.1 kg grid and `check_bio_depot_batch`."""
    return _check_designated_depot(DEFAULT_BIO_LIMITS, lim, caps, ss, depot, masses)


def check_designated_sphere2018_depot_batch(lim: BioLimits, caps, ss, depot: BioDepotSpec,
                                            masses) -> bool:
    """Mirror of Lean `checkDesignatedSphere2018DepotBatch` (Tier 2, 550 µg profile)."""
    return _check_designated_depot(SPHERE_2018_BIO_LIMITS, lim, caps, ss, depot, masses)


def check_frozen_bio_depot_sheet(ss, masses) -> bool:
    """Mirror of Lean `checkFrozenBioDepotSheet` (Tier 3): the stocks must be exactly
    `FROZEN_BIO_STOCKS` (Lean `stocks7`), then the designated check."""
    ss, masses = _bio_seq(ss, "stocks"), _bio_fracs(masses, "masses")
    return (ss == FROZEN_BIO_STOCKS and len(masses) == 7
            and check_designated_bio_depot_batch(DEFAULT_BIO_LIMITS, BASELINE_CAPS, ss,
                                                 DEFAULT_BIO_DEPOT, masses))


def check_frozen_sphere2018_depot_sheet(ss, masses) -> bool:
    """Mirror of Lean `checkFrozenSphere2018DepotSheet` (Tier 3, 550 µg profile)."""
    ss, masses = _bio_seq(ss, "stocks"), _bio_fracs(masses, "masses")
    return (ss == FROZEN_BIO_STOCKS and len(masses) == 7
            and check_designated_sphere2018_depot_batch(SPHERE_2018_BIO_LIMITS, BASELINE_CAPS, ss,
                                                        DEFAULT_BIO_DEPOT, masses))


def check_designated_bio_scenario(lim: BioLimits, caps, ss, xs) -> bool:
    """Mirror of Lean `checkDesignatedBioScenario` on `bioRationOf ss xs` (Gate 3 `P8-05`)."""
    return evaluate_designated_bio_scenario(lim, caps, ss, xs) == "verified"


def evaluate_designated_bio_scenario(lim: BioLimits, caps, ss, xs) -> str:
    """Mirror of Lean `evaluateDesignatedBioScenario` on `bioRationOf ss xs` (Gate 3 `P8-05`):
    "invalid" unless the ration is valid with canonical roles and distinct non-blank trimmed
    names, then "verified" / "indeterminate"."""
    ss, caps, xs = _bio_seq(ss, "stocks"), _bio_fracs(caps, "caps"), _bio_fracs(xs, "amounts")
    verdict = evaluate_bio(lim, caps, ss, xs)
    if verdict == "invalid" or tuple(s.role for s in ss) != CANONICAL_BIO_ROLES \
            or not bio_names_trimmed_distinct(ss):
        return "invalid"
    return verdict


def evaluate_frozen_bio_scenario(caps, xs) -> str:
    """Mirror of Lean `evaluateFrozenBioScenario`: `DEFAULT_BIO_LIMITS` and `FROZEN_BIO_STOCKS`
    bound, seven amounts required."""
    caps, xs = _bio_fracs(caps, "caps"), _bio_fracs(xs, "amounts")
    if len(xs) != 7:
        return "invalid"
    return evaluate_designated_bio_scenario(DEFAULT_BIO_LIMITS, caps, FROZEN_BIO_STOCKS, xs)


def lean_iv(iv) -> str:
    return f"⟨{q(iv[0])}, {q(iv[1])}⟩"


def lean_bio(s: BioCommodity) -> str:
    ivs = ", ".join(lean_iv(iv) for iv in (*s.comp, s.residual, *s.traces))
    return f"⟨{lean_str(s.name)}, .{BIO_ROLES[s.role]}, {ivs}, {q(s.cost)}⟩"


def lean_bio_nom(comp, traces) -> str:
    return "⟨⟨" + ", ".join(q(v) for v in comp) + "⟩, " + ", ".join(q(v) for v in traces) + "⟩"


def render_phase8(csv_path: Path) -> tuple:
    import re
    lim, base = DEFAULT_BIO_LIMITS, BASELINE_CAPS
    ss = load_bio_stocks(csv_path)
    noms = [nominal_bio(s) for s in ss]
    nom = solve_exact(build_bio_lp(lim, base, noms))
    boxc = solve_exact(build_bio_lp(lim, base, ss, box=True))
    slab = solve_exact(build_bio_lp(lim, base, ss))
    box_failed = bio_failed_rows(lim, base, ss, slab.x, box=True)
    tight = replace(lim, max_ration_kg=TIGHT_BIO_MAX_KG)
    tight_box = build_bio_lp(tight, base, ss, box=True)
    if highs(tight_box).status != 2:
        raise ValueError("tight-airlift box LP is not infeasible")
    tight_ray = farkas_ray(tight_box)
    tight_slab = solve_exact(build_bio_lp(tight, base, ss))
    # Case B: nominal optimum on adverse COA traces (nominal proximate lots).
    lots_b = [(s.nominal, (s.traces[0][0], s.traces[1][0], s.traces[2][1], s.traces[3][1]))
              for s in ss]
    b_don = dot([s.traces[3][1] for s in ss], nom.x)
    b_vita = dot([s.traces[1][0] for s in ss], nom.x)
    b_lys = dot([s.traces[0][0] for s in ss], nom.x)
    b_failed = bio_failed_rows(lim, base, ss, nom.x)
    slab_don = dot([s.traces[3][1] for s in ss], slab.x)
    slab_vita = dot([s.traces[1][0] for s in ss], slab.x)
    slab_lys = dot([s.traces[0][0] for s in ss], slab.x)
    shock_lp = build_bio_lp(lim, SHOCK_CAPS, ss)
    if highs(shock_lp).status != 2:
        raise ValueError("Shock S1 LP is not infeasible")
    shock_ray = farkas_ray(shock_lp)
    rescue = solve_exact(build_bio_lp(lim, RESCUE_CAPS, ss))
    mass = solve_exact(build_bio_lp(lim, RESCUE_CAPS, ss, mass=True))
    scale = solve_exact(build_bio_scale_lp(lim, base, ss, DEFAULT_BIO_DEPOT))
    taus = list(DEFAULT_BIO_DEPOT.taus)
    exact_domain = all(x >= t for x, t in zip(scale.x, taus))
    # Fail closed: the template states this claim as a kernel theorem (`decide +kernel`), so a
    # custom CSV that breaks it must stop here, before any output is written.
    if not (exact_domain and scale.x[4] == 0 and scale.x[6] == 0
            and check_bio_scale_deployable(lim, base, ss, DEFAULT_BIO_DEPOT, scale.x)):
        raise ValueError("bio scale optimum is not deployable (scale_exact_domain / "
                         "scale_deployable would not check)")
    sheet = list(BIO_DEPOT_SHEET)
    if not check_designated_bio_depot_batch(lim, base, ss, DEFAULT_BIO_DEPOT, sheet):
        raise ValueError("designated depot sheet fails")
    p = DEFAULT_BIO_DEPOT.batch_persons
    lo_w = [m / p - t for m, t in zip(sheet, taus)]
    hi_w = [m / p + t for m, t in zip(sheet, taus)]
    sheet_cost = dot([s.cost for s in ss], sheet) / p
    worst_don = dot([s.traces[3][1] for s in ss], hi_w)
    worst_vita = dot([s.traces[1][0] for s in ss], lo_w)
    worst_kcal = dot([b_slab_lower(BIO_K["kcal"], s) for s in ss], lo_w)
    corn_d1 = replace(ss[1], traces=(ss[1].traces[0], ss[1].traces[1], CASE_D1_AFLATOXIN,
                                     ss[1].traces[3]))
    d1 = list(CASE_D_BIO[0])
    afl_hi = [s.traces[2][1] for s in ss]
    afl_hi[1] = CASE_D1_AFLATOXIN[1]
    d1_avg = dot(afl_hi, d1) / sum(d1, Fraction(0))
    d1_verdict = evaluate_bio(lim, base, [ss[0], corn_d1] + ss[2:], d1)
    d2_failed = [bio_failed_rows(lim, base, ss, x) for x in CASE_D_BIO[1:]]
    d2b_don = dot([s.traces[3][1] for s in ss], CASE_D_BIO[2])
    # Sphere Handbook 2018 profile (550 µg vitamin A; Gate 3 `P8-01` Option C).
    sph = SPHERE_2018_BIO_LIMITS
    s_nom = solve_exact(build_bio_lp(sph, base, noms))
    s_box = solve_exact(build_bio_lp(sph, base, ss, box=True))
    s_slab = solve_exact(build_bio_lp(sph, base, ss))
    s_scale = solve_exact(build_bio_scale_lp(sph, base, ss, DEFAULT_BIO_DEPOT))
    if not check_bio_scale_deployable(sph, base, ss, DEFAULT_BIO_DEPOT, s_scale.x):
        raise ValueError("Sphere 2018 scale optimum is not deployable "
                         "(sphere_scale_deployable would not check)")
    s_rescue = solve_exact(build_bio_lp(sph, RESCUE_CAPS, ss))
    s_mass = solve_exact(build_bio_lp(sph, RESCUE_CAPS, ss, mass=True))
    s_sheet = list(SPHERE_2018_DEPOT_SHEET)
    if not check_designated_sphere2018_depot_batch(sph, base, ss, DEFAULT_BIO_DEPOT, s_sheet):
        raise ValueError("designated Sphere 2018 depot sheet fails")
    if check_designated_sphere2018_depot_batch(sph, base, ss, DEFAULT_BIO_DEPOT, sheet):
        raise ValueError("historical depot sheet unexpectedly passes the 550 µg profile")
    s_lo = [m / p - t for m, t in zip(s_sheet, taus)]
    s_hi = [m / p + t for m, t in zip(s_sheet, taus)]
    s_sheet_cost = dot([s.cost for s in ss], s_sheet) / p
    s_worst_don = dot([s.traces[3][1] for s in ss], s_hi)
    s_worst_vita = dot([s.traces[1][0] for s in ss], s_lo)
    s_worst_kcal = dot([b_slab_lower(BIO_K["kcal"], s) for s in ss], s_lo)
    hist_vita_550 = worst_vita

    def f6(v):
        return f"{float(v):.6f}"

    def rows(v):
        return "[" + ", ".join(str(i) for i in v) + "]"
    tok = {
        "stocks": ",\n  ".join(lean_bio(s) for s in ss),
        "noms": ",\n  ".join(lean_bio_nom(s.nominal, s.trace_nom) for s in ss),
        "nominal": lean_cert(nom), "nominal_obj": q(nom.obj), "nominal_float": f6(nom.obj),
        "box": lean_cert(boxc), "box_obj": q(boxc.obj), "box_float": f6(boxc.obj),
        "slab": lean_cert(slab), "slab_obj": q(slab.obj), "slab_float": f6(slab.obj),
        "box_por": q(boxc.obj - nom.obj), "slab_por": q(slab.obj - nom.obj),
        "saving": q(boxc.obj - slab.obj), "saving_float": f6(boxc.obj - slab.obj),
        "box_failed": rows(box_failed),
        "tight_kg": q(TIGHT_BIO_MAX_KG), "tight_ray": qlist(tight_ray),
        "tight": lean_cert(tight_slab), "tight_obj": q(tight_slab.obj),
        "tight_float": f6(tight_slab.obj),
        "lots_b": ",\n  ".join(lean_bio_nom(c, t) for c, t in lots_b),
        "b_don": q(b_don), "b_vita": q(b_vita), "b_lys": q(b_lys), "b_failed": rows(b_failed),
        "slab_don": q(slab_don), "slab_vita": q(slab_vita), "slab_lys": q(slab_lys),
        "shock_ray": qlist(shock_ray),
        "rescue": lean_cert(rescue), "rescue_obj": q(rescue.obj), "rescue_float": f6(rescue.obj),
        "shock_cost": q(rescue.obj - slab.obj), "shock_cost_float": f6(rescue.obj - slab.obj),
        "mass": lean_cert(mass), "mass_obj": q(mass.obj), "mass_float": f6(mass.obj),
        "scale": lean_cert(scale), "scale_obj": q(scale.obj), "scale_float": f6(scale.obj),
        "sheet": qlist(sheet), "sheet_cost": q(sheet_cost), "sheet_float": f6(sheet_cost),
        "worst_don": q(worst_don), "worst_vita": q(worst_vita), "worst_kcal": q(worst_kcal),
        "don_margin": q(lim.max_don_ug - worst_don), "vita_margin": q(worst_vita - lim.min_vit_a_ug),
        "kcal_margin": q(worst_kcal - lim.min_kcal),
        "corn_d1": lean_bio(corn_d1), "d1": qlist(d1), "d1_avg": q(d1_avg),
        "d2a": qlist(CASE_D_BIO[1]), "d2b": qlist(CASE_D_BIO[2]),
        "d2a_failed": rows(d2_failed[0]), "d2b_failed": rows(d2_failed[1]), "d2b_don": q(d2b_don),
        "sph_nominal": lean_cert(s_nom), "sph_nominal_obj": q(s_nom.obj),
        "sph_nominal_float": f6(s_nom.obj),
        "sph_box": lean_cert(s_box), "sph_box_obj": q(s_box.obj), "sph_box_float": f6(s_box.obj),
        "sph_slab": lean_cert(s_slab), "sph_slab_obj": q(s_slab.obj),
        "sph_slab_float": f6(s_slab.obj),
        "sph_scale": lean_cert(s_scale), "sph_scale_obj": q(s_scale.obj),
        "sph_scale_float": f6(s_scale.obj),
        "sph_rescue": lean_cert(s_rescue), "sph_rescue_obj": q(s_rescue.obj),
        "sph_rescue_float": f6(s_rescue.obj),
        "sph_mass": lean_cert(s_mass), "sph_mass_obj": q(s_mass.obj),
        "sph_mass_float": f6(s_mass.obj),
        "sph_sheet": qlist(s_sheet), "sph_sheet_cost": q(s_sheet_cost),
        "sph_sheet_float": f6(s_sheet_cost),
        "sph_worst_don": q(s_worst_don), "sph_worst_vita": q(s_worst_vita),
        "sph_worst_kcal": q(s_worst_kcal), "hist_worst_vita": q(hist_vita_550),
    }
    if tuple(ss) == FROZEN_BIO_STOCKS:
        tok["provenance"] = "data/biosecurity_ration_stocks.csv"
    else:
        tok["provenance"] = (f"{_lean_comment_text(csv_path.name)} (CUSTOM CSV, differs from FROZEN_BIO_STOCKS; "
                             "stocks7 reflects caller inputs, not the frozen benchmark)")
    # Single pass over the template only: substituted text (e.g. a name containing `@@x@@`)
    # is never rescanned.
    template = LEAN_TEMPLATE_P8
    if not (tuple(ss) == FROZEN_BIO_STOCKS):
        template = option_a_template(LEAN_TEMPLATE_P8, "stocks7", "List BioCommodity", "FROZEN_BIO_STOCKS")
        tok["canonical_rows"] = ",\n  ".join(lean_bio(s) for s in FROZEN_BIO_STOCKS)
    text = _fill_template(template, tok)
    return text, {"nominal_obj": nom.obj, "box_obj": boxc.obj, "slab_obj": slab.obj, "slab_x": slab.x,
            "nominal_x": nom.x, "box_por": boxc.obj - nom.obj, "slab_por": slab.obj - nom.obj,
            "saving": boxc.obj - slab.obj, "box_failed_rows": box_failed, "tight_ray": tight_ray,
            "tight_obj": tight_slab.obj, "b_don": b_don, "b_vita": b_vita, "b_lys": b_lys,
            "b_failed_rows": b_failed, "slab_don": slab_don, "slab_vita": slab_vita,
            "slab_lys": slab_lys, "shock_ray": shock_ray, "rescue_obj": rescue.obj,
            "shock_cost": rescue.obj - slab.obj, "mass_obj": mass.obj, "scale_obj": scale.obj,
            "scale_x": scale.x, "exact_domain": exact_domain, "sheet_cost": sheet_cost,
            "worst_don": worst_don, "worst_vita": worst_vita, "worst_kcal": worst_kcal,
            "d1_avg": d1_avg, "d1_verdict": d1_verdict, "d2_failed_rows": d2_failed,
            "d2b_don": d2b_don,
            "sphere_nominal_obj": s_nom.obj, "sphere_box_obj": s_box.obj,
            "sphere_slab_obj": s_slab.obj, "sphere_scale_obj": s_scale.obj,
            "sphere_scale_x": s_scale.x, "sphere_rescue_obj": s_rescue.obj,
            "sphere_mass_obj": s_mass.obj, "sphere_sheet_cost": s_sheet_cost,
            "sphere_worst_don": s_worst_don, "sphere_worst_vita": s_worst_vita,
            "sphere_worst_kcal": s_worst_kcal, "hist_sheet_worst_vita": hist_vita_550}


LEAN_TEMPLATE_P8 = """-- GENERATED by python/solve_and_emit.py --emit-phase8 from @@provenance@@.
-- Do not edit by hand. Phase 8 (SPEC.md §11, Option 8A): a biosecurity supply-shock emergency
-- ration with two-layer mycotoxin defense on the untouched SlabCore. Every depot commodity lot
-- has five disjoint proximate fractions closed by a residual ash interval, plus four trace
-- intervals (lysine g/kg, vitamin A µg RAE/kg, total aflatoxins ppb, DON ppb). Weights are free
-- kg per person-day. `Lbio` is the historical 500 µg RAE house profile (Sphere 2011 vitamin A;
-- 2,100 kcal, 10% protein and 17% fat energy), WHO/FAO/UNU 2007 lysine 1.8 g, NASEM 2001
-- vitamin A UL 3,000 µg, WHO 2015 sugar 50 g, FDA CPG 555.400 per-lot aflatoxin 20 ppb (no
-- blending down), FDA 2010 per-lot DON 1 ppm, JECFA 2010 DON PMTDI 60 µg/day. `Lsphere` is the
-- Sphere Handbook 2018 profile (Appendix 6: 550 µg RAE; Gate 3 `P8-01` Option C). Row 8 is a
-- parent-DON-only budget (JECFA's group PMTDI also covers 3-Ac-DON and 15-Ac-DON); FDA's 1 ppm
-- advisory applies to finished wheat products, and the screen on non-wheat stocks is project
-- policy. Fiber is counted at 0 kcal/g: conservative for the energy floor only, anti-conservative
-- for the protein and fat energy shares. COA intervals in data/biosecurity_ration_stocks.csv are
-- synthetic benchmark assumptions.
-- Trusted, not proved: supplier COA honesty and mycotoxin sampling variance, DIAAS / PDCAAS,
-- cooking losses and water safety, modified DON and unmodeled toxins, preformed versus carotenoid
-- vitamin A, a 60 kg reference adult, micronutrients beyond vitamin A, spoilage outside the COA
-- bounds, and depot scoop errors outside ± P τ.
-- HiGHS only chooses a basis; exact rational certificates are rebuilt in Python and re-checked
-- by the kernel. Units: USD per person-day; depot sheets in kg per 1,000 person-days.
import RobustFormulation.BiosecurityRation

namespace RobustFormulation.Phase8Witnesses
open RobustFormulation

set_option maxHeartbeats 16000000

/-- Depot stocks from the biosecurity CSV (canonical order: wheat flour, cornmeal, dried lentils,
    fortified oil, refined sugar, micronutrient premix, microbial protein). -/
def stocks7 : List BioCommodity := [
  @@stocks@@]

/-- Nominal lots (five fractions; lysine, vitamin A, aflatoxin, DON). -/
def nomsBio : List BioNom := [
  @@noms@@]

/-- The designated limits. -/
def Lbio : BioLimits := defaultBioLimits

/-! ## Optimal certificates and the Price of Robustness (`baselineCaps`) -/

/-- Nominal optimum: $@@nominal_float@@/person-day. -/
def nominalCert : PrimalDualCert := @@nominal@@
/-- Independent-box optimum: $@@box_float@@/person-day. -/
def boxCert : PrimalDualCert := @@box@@
/-- `SlabBox 5` optimum: $@@slab_float@@/person-day. -/
def slabCert : PrimalDualCert := @@slab@@

theorem nominal_optimal :
    checkBioSlabOptimal Lbio baselineCaps (nominalBioCommodities stocks7 nomsBio) nominalCert =
      true := by
  decide +kernel
theorem box_optimal : checkBioBoxOptimal Lbio baselineCaps stocks7 boxCert = true := by
  decide +kernel
theorem slab_optimal : checkBioSlabOptimal Lbio baselineCaps stocks7 slabCert = true := by
  decide +kernel

/-- Designated Price of Robustness check: bound to `Lbio`, `baselineCaps`, `stocks7`, `nomsBio`,
    `ε = 0`. -/
def checkDesignatedBioPoR (rob nom : PrimalDualCert) : Bool :=
  checkBioSlabPoR Lbio baselineCaps stocks7 nomsBio rob nom

theorem designated_bio_bindings :
    checkDesignatedBioPoR = checkBioSlabPoR defaultBioLimits baselineCaps stocks7 nomsBio := rfl
theorem bio_designated_por_certified : checkDesignatedBioPoR slabCert nominalCert = true := by
  decide +kernel

theorem bio_nominal_value : nominalCert.primalObj = @@nominal_obj@@ := by decide +kernel
theorem bio_box_value : boxCert.primalObj = @@box_obj@@ := by decide +kernel
theorem bio_slab_value : slabCert.primalObj = @@slab_obj@@ := by decide +kernel
theorem bio_box_por : boxCert.primalObj - nominalCert.primalObj = @@box_por@@ := by decide +kernel
theorem bio_slab_por : slabCert.primalObj - nominalCert.primalObj = @@slab_por@@ := by
  decide +kernel
/-- Box over-conservatism removed by the slab: $@@saving_float@@/person-day. -/
theorem bio_box_saving : boxCert.primalObj - slabCert.primalObj = @@saving@@ := by decide +kernel

/-! ## Slab versus independent box -/

def slabRation : BioRation := bioRationOf stocks7 (Vec.ofList slabCert.primal)

theorem separation_slab_verified : evaluateFrozenBioBenchmark slabRation = .verified := by
  decide +kernel
theorem separation_box_indeterminate : evaluateBioBox Lbio baselineCaps slabRation = .indeterminate := by
  decide +kernel
/-- The slab optimum fails only the independent-box energy row. -/
theorem separation_box_failed_rows :
    (List.range 18).filter (fun i => !decide ((buildBioBoxLP Lbio baselineCaps stocks7).b i ≤
      mulVec (buildBioBoxLP Lbio baselineCaps stocks7).A 7 (Vec.ofList slabCert.primal) i)) =
      @@box_failed@@ := by
  decide +kernel
theorem slabRation_compliant : BioSlabCompliant Lbio baselineCaps slabRation :=
  evaluateFrozenBioBenchmark_verified_sound _ separation_slab_verified
/-- **Anti-blending on the benchmark.** Every admissible realization of the slab optimum has a
    weighted-average aflatoxin of at most 20 ppb. -/
theorem slabRation_avgAflatoxin_le :
    ∀ r lys vitA afl don, RealizesBio slabRation r → RealizesTr (·.lysine) slabRation lys →
      RealizesTr (·.vitA) slabRation vitA → RealizesTr (·.aflatoxin) slabRation afl →
      RealizesTr (·.don) slabRation don →
      bTrSum slabRation afl / bWeightSum slabRation ≤ 20 := by
  intro r lys vitA afl don hr hl hv ha hd
  have hpos : 0 < bWeightSum slabRation := by decide +kernel
  exact bioCompliant_avgAflatoxin_le (slabRation_compliant r lys vitA afl don hr hl hv ha hd) hpos

/-! ## Tight airlift (@@tight_kg@@ kg/person-day): box infeasible, slab verified -/

def LtightKg : BioLimits := { Lbio with maxRationKg := @@tight_kg@@ }
def tightBoxRay : FarkasCert := ⟨@@tight_ray@@⟩
/-- Tight-airlift slab optimum: $@@tight_float@@/person-day. -/
def tightCert : PrimalDualCert := @@tight@@

theorem tightKg_box_ray_checks :
    checkFarkasIneq (buildBioBoxLP LtightKg baselineCaps stocks7).m
      (buildBioBoxLP LtightKg baselineCaps stocks7).n (buildBioBoxLP LtightKg baselineCaps stocks7).A
      (buildBioBoxLP LtightKg baselineCaps stocks7).b tightBoxRay = true := by
  decide +kernel
theorem tightKg_no_box_ration :
    ∀ x : Vec, ¬ BioBoxEndpoints LtightKg baselineCaps (bioRationOf stocks7 x) :=
  bioBoxLP_farkas_sound tightKg_box_ray_checks
theorem tightKg_slab_optimal : checkBioSlabOptimal LtightKg baselineCaps stocks7 tightCert = true := by
  decide +kernel
theorem tightKg_slab_value : tightCert.primalObj = @@tight_obj@@ := by decide +kernel
theorem tightKg_slab_verified :
    evaluateBio LtightKg baselineCaps (bioRationOf stocks7 (Vec.ofList tightCert.primal)) =
      .verified := by
  decide +kernel

/-! ## Case B: the nominal optimum on an adverse COA lot -/

def nominalRation : BioRation := bioRationOf stocks7 (Vec.ofList nominalCert.primal)

/-- Admissible adverse lots: nominal proximate fractions, lysine and vitamin A at their COA floor,
    aflatoxin and DON at their COA ceiling (storage degradation plus a chronic toxin load). -/
def caseBLots : List BioNom := [
  @@lots_b@@]

theorem caseB_lots_admissible : checkNominalBioInSlab stocks7 caseBLots = true := by
  decide +kernel
theorem caseB_nominal_don : bTrSum nominalRation (caseBLots.map (·.don)) = @@b_don@@ := by
  decide +kernel
theorem caseB_nominal_vitA : bTrSum nominalRation (caseBLots.map (·.vitA)) = @@b_vita@@ := by
  decide +kernel
theorem caseB_nominal_lysine : bTrSum nominalRation (caseBLots.map (·.lysine)) = @@b_lys@@ := by
  decide +kernel
/-- The nominal optimum fails energy (slab floor), lysine, vitamin A and DON on the real stocks. -/
theorem caseB_nominal_failed_rows :
    (List.range 18).filter (fun i => !decide ((buildBioSlabLP Lbio baselineCaps stocks7).b i ≤
      mulVec (buildBioSlabLP Lbio baselineCaps stocks7).A 7 (Vec.ofList nominalCert.primal) i)) =
      @@b_failed@@ := by
  decide +kernel
theorem caseB_nominal_indeterminate : evaluateFrozenBioBenchmark nominalRation = .indeterminate := by
  decide +kernel
/-- The adverse lots break the JECFA DON row for the nominal optimum. -/
theorem caseB_nominal_not_compliant : ¬ BioSlabCompliant Lbio baselineCaps nominalRation := by
  intro h
  have R := checkNominalBioInSlab_realizes caseB_lots_admissible (Vec.ofList nominalCert.primal)
  have hc := h _ _ _ _ _ R.1 R.2.1 R.2.2.1 R.2.2.2.1 R.2.2.2.2
  have hd := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e := caseB_nominal_don
  have c : Lbio.maxDonUg = 60 := rfl
  have g : (60 : Rat) < @@b_don@@ := by decide +kernel
  rw [c] at hd
  grind
/-- The slab optimum survives every admissible lot: its worst DON, vitamin A and lysine. -/
theorem caseB_slab_worst :
    bLinSum (fun s => s.don.hi) slabRation = @@slab_don@@ ∧
    bLinSum (fun s => s.vitA.lo) slabRation = @@slab_vita@@ ∧
    bLinSum (fun s => s.lysine.lo) slabRation = @@slab_lys@@ := by
  decide +kernel

/-! ## Shock S1 / Case C: legume quarantine (`shockCaps`) is infeasible -/

def shockRay : FarkasCert := ⟨@@shock_ray@@⟩

theorem shock_ray_checks :
    checkFarkasIneq (buildBioSlabLP Lbio shockCaps stocks7).m (buildBioSlabLP Lbio shockCaps stocks7).n
      (buildBioSlabLP Lbio shockCaps stocks7).A (buildBioSlabLP Lbio shockCaps stocks7).b shockRay =
      true := by
  decide +kernel
theorem shock_no_ration : ∀ x : Vec, ¬ BioSlabEndpoints Lbio shockCaps (bioRationOf stocks7 x) :=
  bioSlabLP_farkas_sound shock_ray_checks
theorem shock_verdict :
    evaluateBioWithFarkas Lbio shockCaps stocks7 [0, 0, 0, 0, 0, 0, 0] shockRay = .infeasible := by
  decide +kernel

/-! ## Rescue R1: microbial-protein countermeasure (`rescueCaps`) -/

/-- Rescue min-cost optimum: $@@rescue_float@@/person-day. -/
def rescueCert : PrimalDualCert := @@rescue@@
/-- Rescue minimum airlift mass: @@mass_float@@ kg/person-day. -/
def massCert : PrimalDualCert := @@mass@@

theorem rescue_optimal : checkBioSlabOptimal Lbio rescueCaps stocks7 rescueCert = true := by
  decide +kernel
theorem rescue_value : rescueCert.primalObj = @@rescue_obj@@ := by decide +kernel
theorem rescue_verified :
    evaluateBio Lbio rescueCaps (bioRationOf stocks7 (Vec.ofList rescueCert.primal)) = .verified := by
  decide +kernel
/-- **Cost of Shock** (rescue optimum minus the baseline slab optimum): $@@shock_cost_float@@
    per person-day. -/
theorem cost_of_shock : rescueCert.primalObj - slabCert.primalObj = @@shock_cost@@ := by
  decide +kernel
theorem mass_optimal : checkBioMassOptimal Lbio rescueCaps stocks7 massCert = true := by
  decide +kernel
theorem mass_value : massCert.primalObj = @@mass_obj@@ := by decide +kernel

/-! ## 1,000-person-day depot scale -/

/-- Weighed continuous optimum: $@@scale_float@@/person-day. -/
def scaleCert : PrimalDualCert := @@scale@@

theorem scale_optimal :
    checkBioScaleOptimal Lbio baselineCaps stocks7 defaultBioDepot scaleCert = true := by
  decide +kernel
theorem scale_value : scaleCert.primalObj = @@scale_obj@@ := by decide +kernel
/-- Exact weighing domain: `x j ≥ τ j` on every bin, and the closed sugar and microbial-protein
    bins are exactly zero. -/
theorem scale_exact_domain :
    allLt 7 (fun j => decide (Vec.ofList defaultBioDepot.taus j ≤ Vec.ofList scaleCert.primal j))
      = true ∧ Vec.ofList scaleCert.primal 4 = 0 ∧ Vec.ofList scaleCert.primal 6 = 0 := by
  decide +kernel
/-- Deployability (Gate 3 `P8-06`): the scale optimum is positive, at least `τ j` on every bin and
    zero on closed bins, so `checkBioScaleDeployable_implies_depot` turns it into a depot sheet. -/
theorem scale_deployable :
    checkBioScaleDeployable Lbio baselineCaps stocks7 defaultBioDepot scaleCert = true := by
  decide +kernel

/-- Designated 1,000-person-day depot sheet on the 0.1 kg grid (kg): $@@sheet_float@@
    per person-day. -/
def bioDepotSheet : List Rat := @@sheet@@

theorem depot_generic_verified :
    evaluateBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot bioDepotSheet = .verified := by
  decide +kernel
theorem depot_designated_verified :
    evaluateDesignatedBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot bioDepotSheet =
      .verified := by
  decide +kernel
theorem depot_cost :
    vsum 7 (fun j => bRowOfFrom (fun _ s => s.costPerKg) 0 stocks7 j * Vec.ofList bioDepotSheet j) /
      1000 = @@sheet_cost@@ := by
  decide +kernel
theorem depot_exact_box :
    allLt 7 (fun j => decide (defaultBioDepot.batchPersons * Vec.ofList defaultBioDepot.taus j ≤
      Vec.ofList bioDepotSheet j)) = true := by
  decide +kernel
/-- Worst DON (`@@worst_don@@` µg), vitamin A (`@@worst_vita@@` µg RAE) and energy
    (`@@worst_kcal@@` kcal) per person-day over the per-person weighing box. -/
theorem depot_worst_case :
    vsum 7 (fun j => bRowOfFrom (fun _ s => s.don.hi) 0 stocks7 j *
      bioDepotHi defaultBioDepot bioDepotSheet j) = @@worst_don@@ ∧
    vsum 7 (fun j => bRowOfFrom (fun _ s => s.vitA.lo) 0 stocks7 j *
      bioDepotLo defaultBioDepot bioDepotSheet j) = @@worst_vita@@ ∧
    vsum 7 (fun j => bRowOfFrom (fun _ s => bKcalK.bSlabLower s) 0 stocks7 j *
      bioDepotLo defaultBioDepot bioDepotSheet j) = @@worst_kcal@@ := by
  decide +kernel
theorem depot_margins :
    (60 : Rat) - @@worst_don@@ = @@don_margin@@ ∧ (@@worst_vita@@ : Rat) - 500 = @@vita_margin@@ ∧
    (@@worst_kcal@@ : Rat) - 2100 = @@kcal_margin@@ := by
  decide +kernel

/-- **Depot soundness.** Every weighing within ±1 kg (wheat, maize, lentils), ±0.2 kg (oil) and
    ±0.02 kg (premix) of the sheet, with the sugar and microbial-protein chutes closed, every
    residual-closed lot in its COA box and every admissible trace concentration meet the modeled
    baseline for each of the 1,000 rations. Every corner of the weighing box is non-negative
    (`P τ j ≤ M j`), so the box is exactly the physical weighing set. The binding margin is
    thin: the worst weighing gives `@@worst_don@@` µg DON per person-day against the JECFA
    `60` µg PMTDI, a margin of `@@don_margin@@` µg. Out-of-box sensitivity: wheat flour
    (280 ppb DON ceiling) weighed a further `1/28` kg ≈ 35.714 g above its box across the
    1,000 rations reaches exactly 60 µg (35 g still passes, 36 g fails; Phase8Regressions
    `wheat_sensitivity`). Four margins are thin (Gate 3 `P8-09`): DON `1/100` µg/day (`1/28` kg
    wheat); protein energy share `1/10000` kcal/day (`1/8982` kg oil at the worst corner); the
    cornmeal cap, `0` kg at `349 + 1 = 350` kg; and energy `703/5000` kcal/day. The theorem is
    about the batch mean: dividing by 1,000 assumes homogeneous mixing and equal portions. Portions
    that vary by ±0.1% keep the mean but can put an individual portion past the 60 µg DON corner.
    Homogeneous mixing, equal division, scale calibration and scoop errors outside the box are
    trusted, not modeled. -/
theorem bio_depot_sound :
    ∀ m : Vec, (∀ j < stocks7.length,
        Vec.ofList bioDepotSheet j - defaultBioDepot.batchPersons * Vec.ofList defaultBioDepot.taus j ≤
          m j ∧
        m j ≤ Vec.ofList bioDepotSheet j +
          defaultBioDepot.batchPersons * Vec.ofList defaultBioDepot.taus j) →
      BioSlabCompliant Lbio baselineCaps
        (bioRationOf stocks7 (fun j => m j / defaultBioDepot.batchPersons)) :=
  checkBioDepotBatch_sound (evaluateBioDepotBatch_verified_sound depot_generic_verified)

/-! ## Frozen depot sheet (Tier 3): bound to `Lbio`, `baselineCaps`, `stocks7`, `defaultBioDepot` -/

/-- Tier 3: certifies **any** valid 0.1 kg-grid 1,000-person-day depot sheet over the frozen
    stocks `stocks7`, with `Lbio`, `baselineCaps` and `defaultBioDepot`; it is not equality to the
    single vector `bioDepotSheet`. Commodity identity behind `stocks7` remains a trusted input. -/
def checkFrozenBioDepotSheet (masses : List Rat) : Bool :=
  decide (masses.length = 7) &&
    checkDesignatedBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot masses

/-- Verdict form of `checkFrozenBioDepotSheet` (any valid sheet over `stocks7`, not one vector). -/
def evaluateFrozenBioDepotSheet (masses : List Rat) : Verdict :=
  evaluateDesignatedBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot masses

theorem frozen_bio_depot_verified : evaluateFrozenBioDepotSheet bioDepotSheet = .verified := by
  decide +kernel

theorem checkFrozenBioDepotSheet_sound {masses : List Rat}
    (h : checkFrozenBioDepotSheet masses = true) :
    masses.length = 7 ∧ checkBioOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < stocks7.length,
        Vec.ofList masses j - defaultBioDepot.batchPersons * Vec.ofList defaultBioDepot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + defaultBioDepot.batchPersons * Vec.ofList defaultBioDepot.taus j) →
      BioSlabCompliant Lbio baselineCaps
        (bioRationOf stocks7 (fun j => m j / defaultBioDepot.batchPersons)) := by
  simp only [checkFrozenBioDepotSheet, Bool.and_eq_true, decide_eq_true_eq] at h
  have s := checkDesignatedBioDepotBatch_sound h.2
  exact ⟨h.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2⟩

theorem evaluateFrozenBioDepotSheet_verified_sound {masses : List Rat}
    (h : evaluateFrozenBioDepotSheet masses = .verified) : checkFrozenBioDepotSheet masses = true := by
  have hc := evaluateDesignatedBioDepotBatch_verified_sound h
  simp only [checkFrozenBioDepotSheet, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checkDesignatedBioDepotBatch_length hc, hc⟩

/-! ## Case D: food-defense rejections -/

/-- Adulterated cornmeal: total aflatoxins up to 35 ppb (over the 20 ppb per-lot limit). -/
def cornmealD1 : BioCommodity := @@corn_d1@@
def stocksD1 : List BioCommodity := stocks7.set 1 cornmealD1
/-- D1: a blend whose average aflatoxin would be under 20 ppb. -/
def caseD1 : List Rat := @@d1@@
/-- D2a: wheat-heavy, lentil-light, premix-heavy blend. -/
def caseD2a : List Rat := @@d2a@@
/-- D2b: every lot clears the 1 ppm DON screen, the diet does not. -/
def caseD2b : List Rat := @@d2b@@

theorem caseD1_lot_quarantined : checkBioCommodityValid Lbio cornmealD1 = false := by
  decide +kernel
/-- Layer 1: the adulterated lot is rejected before blending, even though the blend would
    average `@@d1_avg@@` ppb. -/
theorem caseD1_invalid :
    evaluateBio Lbio baselineCaps (bioRationOf stocksD1 (Vec.ofList caseD1)) = .invalid := by
  decide +kernel
theorem caseD1_blend_average :
    bLinSum (fun s => s.aflatoxin.hi) (bioRationOf stocksD1 (Vec.ofList caseD1)) /
      bWeightSum (bioRationOf stocksD1 (Vec.ofList caseD1)) = @@d1_avg@@ ∧
    (@@d1_avg@@ : Rat) ≤ 20 := by
  decide +kernel
theorem caseD2a_failed_rows :
    (List.range 18).filter (fun i => !decide ((buildBioSlabLP Lbio baselineCaps stocks7).b i ≤
      mulVec (buildBioSlabLP Lbio baselineCaps stocks7).A 7 (Vec.ofList caseD2a) i)) =
      @@d2a_failed@@ := by
  decide +kernel
theorem caseD2b_failed_rows :
    (List.range 18).filter (fun i => !decide ((buildBioSlabLP Lbio baselineCaps stocks7).b i ≤
      mulVec (buildBioSlabLP Lbio baselineCaps stocks7).A 7 (Vec.ofList caseD2b) i)) =
      @@d2b_failed@@ := by
  decide +kernel
/-- Layer 2: `@@d2b_don@@` µg DON per person-day exceeds the 60 µg PMTDI. -/
theorem caseD2b_don :
    bLinSum (fun s => s.don.hi) (bioRationOf stocks7 (Vec.ofList caseD2b)) = @@d2b_don@@ := by
  decide +kernel
theorem caseD2a_rejected :
    evaluateFrozenBioBenchmark (bioRationOf stocks7 (Vec.ofList caseD2a)) = .indeterminate := by
  decide +kernel
theorem caseD2b_rejected :
    evaluateFrozenBioBenchmark (bioRationOf stocks7 (Vec.ofList caseD2b)) = .indeterminate := by
  decide +kernel

/-! ## Frozen supply scenarios (Tier 3, Gate 3 `P8-05`): bound to `Lbio` and `stocks7` -/

/-- A seven-amount ration (kg/person-day) over the frozen stocks `stocks7` with `Lbio`:
    `.invalid` unless there are exactly seven amounts and `evaluateDesignatedBioScenario` accepts
    the ration as valid with canonical roles and distinct trimmed names. -/
def evaluateFrozenBioScenario (caps xs : List Rat) : Verdict :=
  if xs.length = 7 then evaluateDesignatedBioScenario Lbio caps (bioRationOf stocks7 (Vec.ofList xs))
  else .invalid

/-- Baseline supply (`baselineCaps`). -/
def evaluateFrozenBaselineRation (xs : List Rat) : Verdict := evaluateFrozenBioScenario baselineCaps xs
/-- Shock S1 legume quarantine (`shockCaps`). -/
def evaluateFrozenShockRation (xs : List Rat) : Verdict := evaluateFrozenBioScenario shockCaps xs
/-- Rescue R1 microbial-protein countermeasure (`rescueCaps`). -/
def evaluateFrozenRescueRation (xs : List Rat) : Verdict := evaluateFrozenBioScenario rescueCaps xs

theorem evaluateFrozenBioScenario_verified_sound {caps xs : List Rat}
    (h : evaluateFrozenBioScenario caps xs = .verified) :
    xs.length = 7 ∧ BioSlabCompliant Lbio caps (bioRationOf stocks7 (Vec.ofList xs)) := by
  unfold evaluateFrozenBioScenario at h
  split at h
  · exact ⟨by assumption,
      (checkDesignatedBioScenario_sound (evaluateDesignatedBioScenario_verified_sound h)).2.2.2⟩
  · cases h

theorem frozen_baseline_verified : evaluateFrozenBaselineRation slabCert.primal = .verified := by
  decide +kernel
theorem frozen_shock_indeterminate : evaluateFrozenShockRation slabCert.primal = .indeterminate := by
  decide +kernel
theorem frozen_rescue_verified : evaluateFrozenRescueRation rescueCert.primal = .verified := by
  decide +kernel
theorem frozen_scenario_length_invalid :
    evaluateFrozenBaselineRation (slabCert.primal ++ [0]) = .invalid := by
  decide +kernel

/-! ## Sphere Handbook 2018 (550 µg Vitamin A) profile (Option C) -/

/-- Sphere Handbook 2018, Appendix 6 (p. 260): the historical profile with vitamin A
    `≥ 550 µg RAE/person-day`. -/
def Lsphere : BioLimits := sphere2018BioLimits

/-- Sphere 2018 nominal optimum: $@@sph_nominal_float@@/person-day. -/
def sphereNominalCert : PrimalDualCert := @@sph_nominal@@
/-- Sphere 2018 independent-box optimum: $@@sph_box_float@@/person-day. -/
def sphereBoxCert : PrimalDualCert := @@sph_box@@
/-- Sphere 2018 `SlabBox 5` optimum: $@@sph_slab_float@@/person-day. -/
def sphereSlabCert : PrimalDualCert := @@sph_slab@@
/-- Sphere 2018 weighed continuous depot optimum: $@@sph_scale_float@@/person-day. -/
def sphereScaleCert : PrimalDualCert := @@sph_scale@@
/-- Sphere 2018 rescue min-cost optimum: $@@sph_rescue_float@@/person-day. -/
def sphereRescueCert : PrimalDualCert := @@sph_rescue@@
/-- Sphere 2018 rescue minimum airlift mass: @@sph_mass_float@@ kg/person-day. -/
def sphereMassCert : PrimalDualCert := @@sph_mass@@

theorem sphere_nominal_optimal :
    checkBioSlabOptimal Lsphere baselineCaps (nominalBioCommodities stocks7 nomsBio)
      sphereNominalCert = true := by
  decide +kernel
theorem sphere_box_optimal : checkBioBoxOptimal Lsphere baselineCaps stocks7 sphereBoxCert = true := by
  decide +kernel
theorem sphere_slab_optimal :
    checkBioSlabOptimal Lsphere baselineCaps stocks7 sphereSlabCert = true := by
  decide +kernel
theorem sphere_scale_optimal :
    checkBioScaleOptimal Lsphere baselineCaps stocks7 defaultBioDepot sphereScaleCert = true := by
  decide +kernel
theorem sphere_scale_deployable :
    checkBioScaleDeployable Lsphere baselineCaps stocks7 defaultBioDepot sphereScaleCert = true := by
  decide +kernel
theorem sphere_rescue_optimal :
    checkBioSlabOptimal Lsphere rescueCaps stocks7 sphereRescueCert = true := by
  decide +kernel
theorem sphere_mass_optimal : checkBioMassOptimal Lsphere rescueCaps stocks7 sphereMassCert = true := by
  decide +kernel

theorem sphere_nominal_value : sphereNominalCert.primalObj = @@sph_nominal_obj@@ := by decide +kernel
theorem sphere_box_value : sphereBoxCert.primalObj = @@sph_box_obj@@ := by decide +kernel
theorem sphere_slab_value : sphereSlabCert.primalObj = @@sph_slab_obj@@ := by decide +kernel
theorem sphere_scale_value : sphereScaleCert.primalObj = @@sph_scale_obj@@ := by decide +kernel
theorem sphere_rescue_value : sphereRescueCert.primalObj = @@sph_rescue_obj@@ := by decide +kernel
theorem sphere_mass_value : sphereMassCert.primalObj = @@sph_mass_obj@@ := by decide +kernel

/-- Designated Sphere 2018 depot sheet on the 0.1 kg grid (kg): $@@sph_sheet_float@@
    per person-day. -/
def sphereDepotSheet : List Rat := @@sph_sheet@@

theorem sphere_depot_designated_verified :
    evaluateDesignatedSphere2018DepotBatch Lsphere baselineCaps stocks7 defaultBioDepot
      sphereDepotSheet = .verified := by
  decide +kernel
theorem sphere_depot_cost :
    vsum 7 (fun j => bRowOfFrom (fun _ s => s.costPerKg) 0 stocks7 j *
      Vec.ofList sphereDepotSheet j) / 1000 = @@sph_sheet_cost@@ := by
  decide +kernel
/-- Worst DON (`@@sph_worst_don@@` µg), vitamin A (`@@sph_worst_vita@@` µg RAE) and energy
    (`@@sph_worst_kcal@@` kcal) per person-day over the per-person weighing box. -/
theorem sphere_depot_worst_case :
    vsum 7 (fun j => bRowOfFrom (fun _ s => s.don.hi) 0 stocks7 j *
      bioDepotHi defaultBioDepot sphereDepotSheet j) = @@sph_worst_don@@ ∧
    vsum 7 (fun j => bRowOfFrom (fun _ s => s.vitA.lo) 0 stocks7 j *
      bioDepotLo defaultBioDepot sphereDepotSheet j) = @@sph_worst_vita@@ ∧
    vsum 7 (fun j => bRowOfFrom (fun _ s => bKcalK.bSlabLower s) 0 stocks7 j *
      bioDepotLo defaultBioDepot sphereDepotSheet j) = @@sph_worst_kcal@@ := by
  decide +kernel

/-- Tier 3 Sphere 2018: any valid 0.1 kg-grid depot sheet over the frozen `stocks7`, with
    `Lsphere`, `baselineCaps` and `defaultBioDepot`. -/
def checkFrozenSphere2018DepotSheet (masses : List Rat) : Bool :=
  decide (masses.length = 7) &&
    checkDesignatedSphere2018DepotBatch Lsphere baselineCaps stocks7 defaultBioDepot masses

/-- Verdict form of `checkFrozenSphere2018DepotSheet`. -/
def evaluateFrozenSphere2018DepotSheet (masses : List Rat) : Verdict :=
  evaluateDesignatedSphere2018DepotBatch Lsphere baselineCaps stocks7 defaultBioDepot masses

theorem frozen_sphere_depot_verified :
    evaluateFrozenSphere2018DepotSheet sphereDepotSheet = .verified := by
  decide +kernel
/-- The historical 500 µg sheet is not a Sphere 2018 sheet: its worst-case vitamin A is
    `@@hist_worst_vita@@ < 550` µg RAE (row 6). -/
theorem frozen_sphere_rejects_historical_sheet :
    evaluateFrozenSphere2018DepotSheet bioDepotSheet = .indeterminate := by
  decide +kernel

theorem checkFrozenSphere2018DepotSheet_sound {masses : List Rat}
    (h : checkFrozenSphere2018DepotSheet masses = true) :
    masses.length = 7 ∧ checkBioOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < stocks7.length,
        Vec.ofList masses j - defaultBioDepot.batchPersons * Vec.ofList defaultBioDepot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + defaultBioDepot.batchPersons * Vec.ofList defaultBioDepot.taus j) →
      BioSlabCompliant Lsphere baselineCaps
        (bioRationOf stocks7 (fun j => m j / defaultBioDepot.batchPersons)) := by
  simp only [checkFrozenSphere2018DepotSheet, Bool.and_eq_true, decide_eq_true_eq] at h
  have s := checkDesignatedSphere2018DepotBatch_sound h.2
  exact ⟨h.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2⟩

theorem evaluateFrozenSphere2018DepotSheet_verified_sound {masses : List Rat}
    (h : evaluateFrozenSphere2018DepotSheet masses = .verified) :
    checkFrozenSphere2018DepotSheet masses = true := by
  have hc := evaluateDesignatedSphere2018DepotBatch_verified_sound h
  simp only [checkFrozenSphere2018DepotSheet, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checkDesignatedSphere2018DepotBatch_length hc, hc⟩

end RobustFormulation.Phase8Witnesses
"""


# ---------------------------------------------------------------------------
# Phase 8.1 (SPEC.md §12, Track E): operational guardbands, universal fiber energy
# `e_fib ∈ [0, fibMax]` and individual portion heterogeneity `α ∈ [1 - δ_p, 1 + δ_p]`.
# Mirrors RobustFormulation/BioOperational.lean. Trusted, not proved: portion scaling assumes
# homogeneous batch mixing (every portion is `α / P` of the same blend; single-scoop
# segregation or demixing is not modeled), plus every Phase 8 exclusion.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BioMargins:
    """Mirror of Lean `BioMargins` (per person-day guardbands). Manual `__slots__` (Python 3.9
    has no `slots=True`): no live `__dict__`, so `vars()` raises `TypeError`."""

    __slots__ = ("margin_kcal", "margin_prot_share", "margin_fat_share", "margin_lysine_g",
                 "margin_vit_a_ug", "margin_don_ug", "margin_cap_kg")
    margin_kcal: Fraction
    margin_prot_share: Fraction
    margin_fat_share: Fraction
    margin_lysine_g: Fraction
    margin_vit_a_ug: Fraction
    margin_don_ug: Fraction
    margin_cap_kg: Fraction


@dataclass(frozen=True)
class BioOpSpec:
    """Mirror of Lean `BioOpSpec`: fiber energy range `[0, fib_max]` kcal/kg, portion band
    `±delta_p` and guardbands. Manual `__slots__`."""

    __slots__ = ("fib_max", "delta_p", "margins")
    fib_max: Fraction
    delta_p: Fraction
    margins: BioMargins


#: Mirror of Lean `zeroBioMargins` / `defaultBioMargins` / `defaultBioOpSpec`.
ZERO_BIO_MARGINS = BioMargins(*(Fraction(0),) * 7)
DEFAULT_BIO_MARGINS = BioMargins(Fraction(25), Fraction(1, 200), Fraction(1, 200), Fraction(0),
                                 Fraction(20), Fraction(3), Fraction(1, 200))
DEFAULT_BIO_OP_SPEC = BioOpSpec(Fraction(2000), Fraction(1, 20), DEFAULT_BIO_MARGINS)
#: Mirror of Lean `resilientCaps` (kg/person-day) and `resilientDepot`.
RESILIENT_CAPS = (Fraction(7, 20), Fraction(7, 20), Fraction(3, 20), Fraction(2, 25),
                  Fraction(1, 20), Fraction(1, 100), Fraction(3, 50))
RESILIENT_DEPOT = BioDepotSpec(Fraction(1000), (Fraction(1, 1000), Fraction(1, 1000),
                                                Fraction(1, 1000), Fraction(1, 5000), Fraction(0),
                                                Fraction(1, 50000), Fraction(1, 5000)))
#: Designated guardbanded 1,000-person-day depot sheet on the 0.1 kg grid (kg; SPEC.md §12.3).
OP_GUARD_DEPOT_SHEET = (Fraction(63, 2), Fraction(3439, 10), Fraction(1439, 10), Fraction(318, 5),
                        Fraction(0), Fraction(17, 10), Fraction(161, 10))
#: Phase 8.1 scenario bands.
P81_FIB_MAX = Fraction(2000)
P81_DELTA_2 = Fraction(1, 50)
P81_DELTA_5 = Fraction(1, 20)
P81_DELTA_10 = Fraction(1, 10)
#: Rows reported with sheet slacks (energy, shares, lysine, vitamin A, DON, cornmeal and lentil
#: caps), in Lean `bioOpDepotSlack` order.
P81_SLACK_ROWS = (2, 3, 4, 5, 6, 8, 12, 13)


def _op_rat(v, label: str = "value") -> Fraction:
    """Phase 8.1 exact-rational coercion (Gate 3 `P81-02` / `P81-G01`): accepts `Fraction`,
    non-`bool` `int` and finite `Decimal` only. `float`, `bool`, `None`, strings, non-finite
    `Decimal` and every other type raise ValueError, so no binary64 rounding ever enters a
    Phase 8.1 slack (`2100.0 + Fraction(1, 10**16)` would silently drop the `10**-16`)."""
    if isinstance(v, bool) or not isinstance(v, (Fraction, int, Decimal)):
        raise ValueError(f"{label} must be an exact rational (Fraction, int or finite Decimal), "
                         f"not {type(v).__name__}")
    if isinstance(v, Decimal) and not v.is_finite():
        raise ValueError(f"{label} must be finite, not {v}")
    return Fraction(v)


def _op_fracs(x, label: str) -> tuple:
    """`_bio_seq` (materialize once; `str` / `bytes` / non-iterables raise ValueError), then
    `_op_rat` on every element: `bool`, `float`, `NaN` / `Infinity` and `"x"` raise ValueError."""
    return tuple(_op_rat(v, label) for v in _bio_seq(x, label))


def _exact_bio_limits(lim) -> BioLimits:
    """A `BioLimits` with all 13 fields coerced by `_op_rat`. Raises ValueError on any other
    type or on a `float` / `bool` / non-finite field (e.g. `min_kcal = 2100.0`)."""
    if not isinstance(lim, BioLimits):
        raise ValueError(f"limits must be BioLimits, not {type(lim).__name__}")
    return BioLimits(*(_op_rat(getattr(lim, f), f"limits.{f}") for f in BioLimits.__slots__))


def _exact_bio_depot(depot) -> BioDepotSpec:
    """A `BioDepotSpec` with an exact batch size and an exact tolerance tuple. Raises ValueError
    on a wrong type, a non-sequence `taus` or any non-exact value."""
    if not isinstance(depot, BioDepotSpec) or not isinstance(depot.taus, (tuple, list)):
        raise ValueError("depot must be a BioDepotSpec with a tuple or list of tolerances")
    return BioDepotSpec(_op_rat(depot.batch_persons, "depot.batch_persons"),
                        tuple(_op_rat(t, "depot.taus") for t in depot.taus))


def _op_depot_valid(ss, depot) -> bool:
    """Lean `checkBioDepotValid` on exact inputs: positive batch, one non-negative tolerance per
    stock. False, never an exception, on a malformed or non-exact depot."""
    try:
        ss, d = _bio_seq(ss, "stocks"), _exact_bio_depot(depot)
    except ValueError:
        return False
    return d.batch_persons > 0 and len(d.taus) == len(ss) and all(t >= 0 for t in d.taus)


def _op_commodity_exact(s) -> bool:
    """`bio_commodity_shape_valid` plus `_op_rat` on every interval end and the cost. Note
    `isinstance(False, int)` is True in Python, so the frozen shape guard alone accepts `bool`."""
    if not bio_commodity_shape_valid(s):
        return False
    try:
        for iv in (*s.comp, s.residual, *s.traces):
            _op_rat(iv[0], "commodity interval")
            _op_rat(iv[1], "commodity interval")
        _op_rat(s.cost, "commodity cost")
    except ValueError:
        return False
    return True


def _op_stocks_valid(lim, caps, ss) -> bool:
    """Lean `checkBioStocksValid` on exact inputs: exact limits (`_exact_bio_limits`), exact
    caps, exact commodity records and then the frozen `bio_stocks_valid`. False, never an
    exception, on any malformed or non-exact input."""
    try:
        lim, ss, caps = _exact_bio_limits(lim), _bio_seq(ss, "stocks"), _op_fracs(caps, "caps")
    except ValueError:
        return False
    return all(_op_commodity_exact(s) for s in ss) and bio_stocks_valid(lim, caps, ss)


def _op_scale_failures(taus, xs) -> list[int]:
    """Bins that break the `checkBioOpScaleDeployable` side conditions: `x_j < tau_j`, or a
    closed bin (`tau_j = 0`) with `x_j != 0`."""
    return [j for j, (t, x) in enumerate(zip(taus, xs)) if x < t or (t == 0 and x != 0)]


def unbuffered_op_spec(fib_max, delta_p) -> BioOpSpec:
    """Mirror of Lean `unbufferedOpSpec`: no guardbands. Raises ValueError unless both values
    are exact rationals (`unbuffered_op_spec(2000, 0.05)` is rejected: `Fraction(0.05)` is
    `3602879701896397/72057594037927936`, not `1/20`)."""
    return BioOpSpec(_op_rat(fib_max, "fib_max"), _op_rat(delta_p, "delta_p"), ZERO_BIO_MARGINS)


def _margin_values(m) -> tuple:
    if not isinstance(m, BioMargins):
        raise ValueError(f"margins must be BioMargins, not {type(m).__name__}")
    return tuple(_op_rat(getattr(m, f), f"margins.{f}") for f in BioMargins.__slots__)


def bio_margins_valid(m) -> bool:
    """Lean `checkBioMarginsValid`: every guardband an exact non-negative rational. Always a
    `bool`: False (never OverflowError) on `inf`, `NaN`, `float`, `bool` or a malformed shape."""
    try:
        return all(v >= 0 for v in _margin_values(m))
    except (ValueError, TypeError):
        return False


def _op_spec_values(op) -> tuple:
    """`(fib_max, delta_p)` of a `BioOpSpec`, exact. Raises ValueError otherwise."""
    if not isinstance(op, BioOpSpec):
        raise ValueError(f"operational spec must be BioOpSpec, not {type(op).__name__}")
    return _op_rat(op.fib_max, "fib_max"), _op_rat(op.delta_p, "delta_p")


def bio_op_spec_valid(op) -> bool:
    """Lean `checkBioOpSpecValid`: `0 <= fib_max`, `0 <= delta_p < 1`, non-negative margins.
    Always a `bool`: False (never OverflowError) on `inf`, `NaN`, `float`, `bool` or a
    malformed shape."""
    try:
        fib, dp = _op_spec_values(op)
    except (ValueError, TypeError):
        return False
    return fib >= 0 and 0 <= dp < 1 and bio_margins_valid(op.margins)


def tighten_bio_caps(caps, buf) -> tuple:
    """Lean `tightenBioCaps`: subtract `buf` from every positive cap, keep zero caps at zero.
    A cap in `(0, buf)` goes negative (rejected downstream), never clamped to 0. Exact inputs
    only (ValueError otherwise)."""
    caps, buf = _op_fracs(caps, "caps"), _op_rat(buf, "cap buffer")
    return tuple(Fraction(0) if c == 0 else c - buf for c in caps)


def tighten_bio_op_limits(lim: BioLimits, op: BioOpSpec) -> BioLimits:
    """Lean `tightenBioOpLimits`. Raises ValueError unless `lim` is exact (`_exact_bio_limits`:
    `min_kcal = 2100.0` is rejected) and `bio_op_spec_valid(op)` (so `1 - delta_p > 0`)."""
    lim = _exact_bio_limits(lim)
    if not bio_op_spec_valid(op):
        raise ValueError("invalid operational spec (fib_max, delta_p or margins)")
    _, dp = _op_spec_values(op)
    m = dict(zip(BioMargins.__slots__, _margin_values(op.margins)))
    return replace(lim,
                   min_kcal=(lim.min_kcal + m["margin_kcal"]) / (1 - dp),
                   min_prot_share=lim.min_prot_share + m["margin_prot_share"],
                   min_fat_share=lim.min_fat_share + m["margin_fat_share"],
                   min_lysine_g=(lim.min_lysine_g + m["margin_lysine_g"]) / (1 - dp),
                   min_vit_a_ug=(lim.min_vit_a_ug + m["margin_vit_a_ug"]) / (1 - dp),
                   max_vit_a_ug=lim.max_vit_a_ug / (1 + dp),
                   max_don_ug=(lim.max_don_ug - m["margin_don_ug"]) / (1 + dp),
                   max_sugar_kg=lim.max_sugar_kg / (1 + dp))


def bio_op_valid(lim: BioLimits, caps, op) -> bool:
    """Lean `checkBioOpValid`: valid limits and caps, a valid spec, valid tightened limits and
    tightened caps (a cap in `(0, margin_cap_kg)` fails here). Non-exact limits or spec give
    False; a non-sequence or non-exact cap element raises ValueError (as in Phase 8)."""
    caps = _op_fracs(caps, "caps")
    try:
        lim = _exact_bio_limits(lim)
    except ValueError:
        return False
    if not (bio_limits_valid(lim) and all(c >= 0 for c in caps) and bio_op_spec_valid(op)):
        return False
    tight = tighten_bio_caps(caps, _margin_values(op.margins)[6])
    return bio_limits_valid(tighten_bio_op_limits(lim, op)) and all(c >= 0 for c in tight)


def bio_op_rows(lim: BioLimits, caps, op: BioOpSpec, ss):
    """Exact mirror of Lean `bioOpRow`: `bio_rows` on the tightened limits and caps, with rows
    3–4 (protein and fat energy shares) at fiber factor `fib_max`. Raises ValueError on
    non-exact or invalid stocks / limits / spec, or unless there is exactly one cap per stock
    (never zero-padded). Every coefficient and right-hand side is an exact `Fraction`."""
    ss, caps = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps")
    if len(caps) != len(ss):
        raise ValueError(f"need one stock cap per stock: {len(caps)} caps for {len(ss)} stocks")
    lim = _exact_bio_limits(lim)
    if not _op_stocks_valid(lim, caps, ss):
        raise ValueError("invalid or non-exact biosecurity stocks")
    tl = tighten_bio_op_limits(lim, op)
    fib, _ = _op_spec_values(op)
    rows = bio_rows(tl, tighten_bio_caps(caps, _margin_values(op.margins)[6]), ss)
    rows[3] = ([b_slab_lower(bio_prot_share_k_with(tl.min_prot_share, fib), s) for s in ss],
               Fraction(0))
    rows[4] = ([b_slab_lower(bio_fat_share_k_with(tl.min_fat_share, fib), s) for s in ss],
               Fraction(0))
    return rows


def require_bio_op(lim: BioLimits, caps, op, ss) -> None:
    ss, caps = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps")
    if not _op_stocks_valid(lim, caps, ss):
        raise ValueError("invalid biosecurity stocks (non-exact values, limits, caps, shape, "
                         "quarantine, bounds, duplicates or empty slab)")
    if not bio_op_valid(lim, caps, op):
        raise ValueError("invalid operational configuration (spec, margins, tightened limits or "
                         "a positive cap below the cap buffer)")


def build_bio_op_lp(lim: BioLimits, caps, op: BioOpSpec, ss) -> LP:
    """Lean `buildBioOpSlabLP` (cost objective)."""
    ss, caps = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps")
    require_bio_op(lim, caps, op, ss)
    rows = bio_op_rows(lim, caps, op, ss)
    return LP([r[0] for r in rows], [r[1] for r in rows], [Fraction(s.cost) for s in ss])


def build_bio_op_scale_lp(lim: BioLimits, caps, op: BioOpSpec, ss, depot: BioDepotSpec) -> LP:
    """Lean `buildBioOpScaleLP`: every operational row shifted by `sum |A_ij| tau_j`; a closed
    position's cap row is raised to 0 when the shifted value is not positive."""
    ss, caps = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps")
    require_bio_op(lim, caps, op, ss)
    if not _op_depot_valid(ss, depot):
        raise ValueError("invalid depot spec (type, exactness, batch, tolerance count or sign)")
    taus = _exact_bio_depot(depot).taus
    out = []
    for i, (a, rhs) in enumerate(bio_op_rows(lim, caps, op, ss)):
        v = rhs + sum((qabs(aj) * t for aj, t in zip(a, taus)), Fraction(0))
        if i >= 11 and taus[i - 11] == 0 and v <= 0:
            v = Fraction(0)
        out.append((a, v))
    return LP([r[0] for r in out], [r[1] for r in out], [Fraction(s.cost) for s in ss])


def evaluate_bio_op(lim: BioLimits, caps, op, ss, xs) -> str:
    """Mirror of Lean `evaluateBioOp` on `bioRationOf ss xs`. Non-exact caps / amounts raise
    ValueError; non-exact limits, spec or stocks give "invalid"."""
    ss, caps, xs = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps"), _op_fracs(xs, "amounts")
    if not (len(xs) == len(ss) and all(x >= 0 for x in xs) and _op_stocks_valid(lim, caps, ss)
            and bio_op_valid(lim, caps, op)):
        return "invalid"
    rows = bio_op_rows(lim, caps, op, ss)
    lhs = mat_vec([r[0] for r in rows], list(xs))
    return "verified" if all(v >= r[1] for v, r in zip(lhs, rows)) else "indeterminate"


def bio_op_failed_rows(lim: BioLimits, caps, op, ss, xs) -> list[int]:
    """Indices of the operational rows `xs` fails. Raises ValueError on invalid inputs, unless
    there is exactly one amount per stock, or on any negative amount (Gate 3 `P81-03b`: Lean
    `evaluateBioOp` calls such a ration `.invalid`, so no row diagnosis applies)."""
    ss, caps, xs = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps"), _op_fracs(xs, "amounts")
    require_bio_op(lim, caps, op, ss)
    if len(xs) != len(ss):
        raise ValueError(f"need one amount per stock: {len(xs)} amounts for {len(ss)} stocks")
    if any(x < 0 for x in xs):
        raise ValueError("amounts must be non-negative")
    rows = bio_op_rows(lim, caps, op, ss)
    lhs = mat_vec([r[0] for r in rows], list(xs))
    return [i for i, (v, r) in enumerate(zip(lhs, rows)) if v < r[1]]


def check_bio_op_scale_deployable(lim: BioLimits, caps, op, ss, depot: BioDepotSpec, xs) -> bool:
    """Every side condition of Lean `checkBioOpScaleDeployable` on the inputs and a scale
    primal `xs` (Gate 3 `P81-03a`): exact valid stocks (`_op_stocks_valid`), a valid operational
    configuration (`bio_op_valid`), a valid exact depot, one amount per stock, a positive total,
    `tau_j <= x_j` and closed bins at zero. LP optimality is not checked here: `solve_exact`
    rebuilds the certificate and Lean checks it (`checkBioOpScaleOptimal`)."""
    ss, caps, xs = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps"), _op_fracs(xs, "amounts")
    if not (_op_stocks_valid(lim, caps, ss) and bio_op_valid(lim, caps, op)
            and _op_depot_valid(ss, depot) and len(xs) == len(ss)):
        return False
    taus = _exact_bio_depot(depot).taus
    return sum(xs, Fraction(0)) > 0 and not _op_scale_failures(taus, xs)


def bio_op_depot_inputs_valid(lim: BioLimits, caps, op, ss, depot: BioDepotSpec, masses) -> bool:
    """Lean `checkBioOpDepotInputsValid` (`checkBioDepotInputsValid && checkBioOpValid`) on
    exact inputs: one mass per stock, valid exact stocks and depot, the MassBox
    (`P tau_j <= M_j`), closed bins at zero, a positive total and a valid configuration."""
    ss, caps, masses = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps"), _op_fracs(masses, "masses")
    if not (len(masses) == len(ss) and _op_stocks_valid(lim, caps, ss)
            and _op_depot_valid(ss, depot) and bio_op_valid(lim, caps, op)):
        return False
    d = _exact_bio_depot(depot)
    p = d.batch_persons
    return (all(p * t <= m and (t != 0 or m == 0) for m, t in zip(masses, d.taus))
            and sum(masses, Fraction(0)) > 0)


def bio_op_depot_slacks(lim: BioLimits, caps, op, ss, depot: BioDepotSpec, masses) -> list:
    """Lean `bioOpDepotSlack` for every row: worst-corner left side minus right-hand side, in
    exact `Fraction`s. Raises ValueError on malformed or non-exact inputs."""
    ss, caps, masses = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps"), _op_fracs(masses, "masses")
    if not bio_op_depot_inputs_valid(lim, caps, op, ss, depot, masses):
        raise ValueError("malformed operational depot inputs (see checkBioOpDepotInputsValid)")
    d = _exact_bio_depot(depot)
    p = d.batch_persons
    return [sum((lower_term(aj, m / p - t, m / p + t) for aj, m, t in zip(a, masses, d.taus)),
                Fraction(0)) - rhs
            for a, rhs in bio_op_rows(lim, caps, op, ss)]


def bio_op_depot_failures(lim: BioLimits, caps, op, ss, depot: BioDepotSpec, masses) -> list[int]:
    """Mirror of Lean `checkBioOpDepotRows`: rows with negative worst-corner slack."""
    return [i for i, v in enumerate(bio_op_depot_slacks(lim, caps, op, ss, depot, masses)) if v < 0]


def check_bio_op_depot_batch(lim: BioLimits, caps, op, ss, depot: BioDepotSpec, masses) -> bool:
    """Mirror of Lean `checkBioOpDepotBatch` (Tier 1, generic). Non-exact caps / masses raise
    ValueError; non-exact limits, spec, depot or stocks give False."""
    ss, caps, masses = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps"), _op_fracs(masses, "masses")
    if not bio_op_depot_inputs_valid(lim, caps, op, ss, depot, masses):
        return False
    return not bio_op_depot_failures(lim, caps, op, ss, depot, masses)


def check_designated_op_depot_batch(lim: BioLimits, caps, op, ss, depot: BioDepotSpec,
                                    masses) -> bool:
    """Mirror of Lean `checkDesignatedOpDepotBatch` (Tier 2): `SPHERE_2018_BIO_LIMITS`,
    `RESILIENT_CAPS`, `RESILIENT_DEPOT`, `DEFAULT_BIO_OP_SPEC`, canonical role order, distinct
    non-blank trimmed names, the 0.1 kg grid and `check_bio_op_depot_batch`. Names are trimmed
    of ASCII whitespace only (Lean `bioTrimName`, kept reducible for the kernel); Unicode name
    hygiene is enforced at CSV ingestion (`validate_bio_csv`), not on direct records."""
    ss, caps, masses = _bio_seq(ss, "stocks"), _op_fracs(caps, "caps"), _op_fracs(masses, "masses")
    return (lim == SPHERE_2018_BIO_LIMITS and caps == RESILIENT_CAPS
            and depot == RESILIENT_DEPOT and op == DEFAULT_BIO_OP_SPEC
            and all(bio_commodity_shape_valid(s) for s in ss)
            and tuple(s.role for s in ss) == CANONICAL_BIO_ROLES
            and bio_names_trimmed_distinct(ss)
            and all((m * 10).denominator == 1 for m in masses)
            and check_bio_op_depot_batch(lim, caps, op, ss, depot, masses))


def check_frozen_op_depot_sheet(ss, masses) -> bool:
    """Mirror of Lean `checkFrozenOpDepotSheet` (Tier 3): the stocks must be exactly
    `FROZEN_BIO_STOCKS` (Lean `stocks7`), then the designated check. It certifies any valid
    0.1 kg grid sheet over those stocks, not only `OP_GUARD_DEPOT_SHEET`."""
    ss, masses = _bio_seq(ss, "stocks"), _op_fracs(masses, "masses")
    return (ss == FROZEN_BIO_STOCKS and len(masses) == 7
            and check_designated_op_depot_batch(SPHERE_2018_BIO_LIMITS, RESILIENT_CAPS,
                                                DEFAULT_BIO_OP_SPEC, ss, RESILIENT_DEPOT, masses))


def _active_rows(ray) -> list[int]:
    return [i for i, v in enumerate(ray) if v != 0]


#: The canonical Phase 8.1 source, resolved next to this module (independent of the cwd).
_P81_CANON_CSV = Path(__file__).resolve().parent.parent / "data" / "biosecurity_ration_stocks.csv"


def render_phase8_1(csv_path: Path) -> tuple:
    import re
    sph, base = SPHERE_2018_BIO_LIMITS, BASELINE_CAPS
    ss = load_bio_stocks(csv_path)
    fib_op = unbuffered_op_spec(P81_FIB_MAX, 0)
    zero_op = unbuffered_op_spec(0, 0)
    op2, op5, op10 = (unbuffered_op_spec(P81_FIB_MAX, d)
                      for d in (P81_DELTA_2, P81_DELTA_5, P81_DELTA_10))
    sph0 = solve_exact(build_bio_op_lp(sph, base, zero_op, ss))
    fib = solve_exact(build_bio_op_lp(sph, base, fib_op, ss))
    cliff2_lp = build_bio_op_lp(sph, base, op2, ss)
    if highs(cliff2_lp).status != 2:
        raise ValueError("baseline ±2% portion LP is not infeasible")
    cliff2_ray = farkas_ray(cliff2_lp)
    res2 = solve_exact(build_bio_op_lp(sph, RESILIENT_CAPS, op2, ss))
    res5 = solve_exact(build_bio_op_lp(sph, RESILIENT_CAPS, op5, ss))
    res5_scale = solve_exact(build_bio_op_scale_lp(sph, RESILIENT_CAPS, op5, ss, RESILIENT_DEPOT))
    rescue5 = solve_exact(build_bio_op_lp(sph, RESCUE_CAPS, op5, ss))
    cliff10_lp = build_bio_op_lp(sph, RESCUE_CAPS, op10, ss)
    if highs(cliff10_lp).status != 2:
        raise ValueError("rescue ±10% portion LP is not infeasible")
    cliff10_ray = farkas_ray(cliff10_lp)
    guard = solve_exact(build_bio_op_scale_lp(sph, RESILIENT_CAPS, DEFAULT_BIO_OP_SPEC, ss,
                                              RESILIENT_DEPOT))
    taus = list(RESILIENT_DEPOT.taus)
    res5_deploy = check_bio_op_scale_deployable(sph, RESILIENT_CAPS, op5, ss, RESILIENT_DEPOT,
                                                res5_scale.x)
    guard_deploy = check_bio_op_scale_deployable(sph, RESILIENT_CAPS, DEFAULT_BIO_OP_SPEC, ss,
                                                 RESILIENT_DEPOT, guard.x)
    # Gate 3 `P81-01`: never emit a `*_deployable ... := by decide +kernel` theorem the kernel
    # would reject. Checked while rendering, before any output is opened (WR-04).
    undeployable = []
    for scen, ok, xs in (("res5_scale", res5_deploy, res5_scale.x),
                         ("guard_scale", guard_deploy, guard.x)):
        if not ok:
            bins = _op_scale_failures(taus, xs)
            empty = "" if sum(xs, Fraction(0)) > 0 else ", empty total mass"
            undeployable.append(f"{scen} (failing bins {bins}{empty})")
    if undeployable:
        raise ValueError("scale optimum not deployable for the resilient depot: "
                         + "; ".join(undeployable) + f" (tolerances {[q(t) for t in taus]})")
    sheet = list(OP_GUARD_DEPOT_SHEET)
    if not check_designated_op_depot_batch(sph, RESILIENT_CAPS, DEFAULT_BIO_OP_SPEC, ss,
                                           RESILIENT_DEPOT, sheet):
        raise ValueError("designated guardbanded depot sheet fails")
    p = RESILIENT_DEPOT.batch_persons
    sheet_cost = dot([s.cost for s in ss], sheet) / p
    sheet_total = sum(sheet, Fraction(0))
    all_slacks = bio_op_depot_slacks(sph, RESILIENT_CAPS, op5, ss, RESILIENT_DEPOT, sheet)
    slacks = [all_slacks[i] for i in P81_SLACK_ROWS]
    sph_sheet = list(SPHERE_2018_DEPOT_SHEET)
    sph_sheet_failed = bio_op_depot_failures(sph, base, op5, ss, DEFAULT_BIO_DEPOT, sph_sheet)

    def f6(v):
        return f"{float(v):.6f}"

    def rows(v):
        return "[" + ", ".join(str(i) for i in v) + "]"
    tok = {
        "stocks": ",\n  ".join(lean_bio(s) for s in ss),
        "sph0": lean_cert(sph0), "sph0_obj": q(sph0.obj), "sph0_float": f6(sph0.obj),
        "fib": lean_cert(fib), "fib_obj": q(fib.obj), "fib_float": f6(fib.obj),
        "fib_por": q(fib.obj - sph0.obj), "fib_por_float": f6(fib.obj - sph0.obj),
        "cliff2_ray": qlist(cliff2_ray), "cliff2_rows": rows(_active_rows(cliff2_ray)),
        "res2": lean_cert(res2), "res2_obj": q(res2.obj), "res2_float": f6(res2.obj),
        "res5": lean_cert(res5), "res5_obj": q(res5.obj), "res5_float": f6(res5.obj),
        "res5_scale": lean_cert(res5_scale), "res5_scale_obj": q(res5_scale.obj),
        "res5_scale_float": f6(res5_scale.obj),
        "rescue5": lean_cert(rescue5), "rescue5_obj": q(rescue5.obj),
        "rescue5_float": f6(rescue5.obj),
        "cliff10_ray": qlist(cliff10_ray), "cliff10_rows": rows(_active_rows(cliff10_ray)),
        "guard": lean_cert(guard), "guard_obj": q(guard.obj), "guard_float": f6(guard.obj),
        "sheet": qlist(sheet), "sheet_cost": q(sheet_cost), "sheet_float": f6(sheet_cost),
        "sheet_total": q(sheet_total), "slack_rows": rows(P81_SLACK_ROWS), "slacks": qlist(slacks),
        "sph_sheet_failed": rows(sph_sheet_failed),
    }
    # Gate 3 `P81-04`: the canonical banner needs the exact canonical source text, not only an
    # equal stock tuple (a notes-only edit parses to `FROZEN_BIO_STOCKS` too).
    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        raw_csv = handle.read()
    try:
        with _P81_CANON_CSV.open("r", encoding="utf-8", newline="") as handle:
            canon_csv = handle.read()
    except OSError:
        canon_csv = None
    if tuple(ss) == FROZEN_BIO_STOCKS and raw_csv == canon_csv:
        tok["provenance"] = "data/biosecurity_ration_stocks.csv"
    elif tuple(ss) == FROZEN_BIO_STOCKS:
        tok["provenance"] = (f"{_lean_comment_text(csv_path.name)} (matches FROZEN_BIO_STOCKS data contract; source "
                             "differs from data/biosecurity_ration_stocks.csv)")
    else:
        tok["provenance"] = (f"{_lean_comment_text(csv_path.name)} (CUSTOM CSV, differs from FROZEN_BIO_STOCKS; "
                             "stocks7 reflects caller inputs, not the frozen benchmark)")
    # Single pass over the template only: substituted text is never rescanned.
    template = LEAN_TEMPLATE_P8_1
    if not (tuple(ss) == FROZEN_BIO_STOCKS):
        template = option_a_template(LEAN_TEMPLATE_P8_1, "stocks7", "List BioCommodity", "FROZEN_BIO_STOCKS")
        tok["canonical_rows"] = ",\n  ".join(lean_bio(s) for s in FROZEN_BIO_STOCKS)
    text = _fill_template(template, tok)
    return text, {"sph0_obj": sph0.obj, "fib_obj": fib.obj, "fib_por": fib.obj - sph0.obj,
            "cliff2_ray": cliff2_ray, "cliff2_rows": _active_rows(cliff2_ray),
            "res2_obj": res2.obj, "res5_obj": res5.obj, "res5_scale_obj": res5_scale.obj,
            "res5_scale_x": res5_scale.x, "res5_deployable": res5_deploy,
            "rescue5_obj": rescue5.obj, "cliff10_ray": cliff10_ray,
            "cliff10_rows": _active_rows(cliff10_ray), "guard_obj": guard.obj,
            "guard_x": guard.x, "guard_deployable": guard_deploy, "sheet_cost": sheet_cost,
            "sheet_total": sheet_total, "slacks": dict(zip(P81_SLACK_ROWS, slacks)),
            "sph_sheet_failed_rows": sph_sheet_failed}


LEAN_TEMPLATE_P8_1 = """-- GENERATED by python/solve_and_emit.py --emit-phase8-1 from @@provenance@@.
-- Do not edit by hand. Phase 8.1 (SPEC.md §12, Track E): operational guardbands, universal fiber
-- energy `e_fib ∈ [0, 2000]` kcal/kg and individual portion heterogeneity
-- `α ∈ [1 - δ_p, 1 + δ_p]` on the untouched Phase 8 biosecurity ration. `2000` kcal/kg is FAO
-- Food and Nutrition Paper 77 Ch. 3's general 2.0 kcal/g (8 kJ/g) fiber factor, derived from an
-- assumed 70% fermentability; it is a modeling band, not an empirical ceiling for every fiber.
-- The carbohydrate coordinate is available carbohydrate as separated in FNP 77 Ch. 2, not total
-- carbohydrate by difference, so lots must be assayed on that basis.
-- Limits are the Sphere Handbook 2018 planning profile `Lsphere` (550 µg RAE vitamin A), a
-- voluntary humanitarian population-planning target, not a statute or an individual clinical
-- standard; every Phase 8 target and witness is unchanged.
-- Trusted, not proved: portion scaling assumes homogeneous batch mixing (each portion is `α / P`
-- of one blend; single-scoop segregation or demixing is not modeled), plus every Phase 8
-- exclusion (supplier COA honesty and bulk mycotoxin sampling variance, modified DON,
-- DIAAS / PDCAAS, cooking losses, water activity, micronutrients beyond vitamin A, a 60 kg
-- reference adult, depot scoop errors outside ± P τ). COA intervals in
-- data/biosecurity_ration_stocks.csv are synthetic benchmark assumptions.
-- HiGHS only chooses a basis; exact rational certificates are rebuilt in Python and re-checked
-- by the kernel. Units: USD per person-day; depot sheets in kg per 1,000 person-days.
import RobustFormulation.BioOperational

namespace RobustFormulation.Phase8_1Witnesses
open RobustFormulation

set_option maxHeartbeats 16000000

/-- Depot stocks from the biosecurity CSV (canonical order: wheat flour, cornmeal, dried lentils,
    fortified oil, refined sugar, micronutrient premix, microbial protein). -/
def stocks7 : List BioCommodity := [
  @@stocks@@]

/-- Sphere Handbook 2018, Appendix 6 (p. 260): 2,100 kcal, 10% protein and 17% fat energy,
    550 µg RAE vitamin A. -/
def Lsphere : BioLimits := sphere2018BioLimits

/-- Fiber energy in `[0, 2000]` kcal/kg, equal portions, no guardbands. -/
def fibOp : BioOpSpec := unbufferedOpSpec 2000 0
/-- Fiber fixed at `0` kcal/kg, equal portions, no guardbands: the Phase 8 rows. -/
def zeroOp : BioOpSpec := unbufferedOpSpec 0 0
/-- Fiber in `[0, 2000]`, portions `±2%`, no guardbands. -/
def op2 : BioOpSpec := unbufferedOpSpec 2000 (1/50)
/-- Fiber in `[0, 2000]`, portions `±5%`, no guardbands (the unbuffered Sphere 2018 planning
    profile of the sheet). -/
def op5 : BioOpSpec := unbufferedOpSpec 2000 (1/20)
/-- Fiber in `[0, 2000]`, portions `±10%`, no guardbands. -/
def op10 : BioOpSpec := unbufferedOpSpec 2000 (1/10)

theorem stocks7_length : stocks7.length = 7 := by decide +kernel

/-! ## 1. Universal fiber energy `[0, 2000]` (`baselineCaps`, `δ_p = 0`) -/

/-- Sphere 2018 slab optimum with fiber at `0` kcal/g: $@@sph0_float@@/person-day. -/
def sph0Cert : PrimalDualCert := @@sph0@@
/-- Universal fiber-energy slab optimum: $@@fib_float@@/person-day. -/
def fibCert : PrimalDualCert := @@fib@@

/-- With `zeroOp` the operational LP is the Phase 8 slab LP, entry by entry. -/
theorem zeroOp_lp_eq_phase8 :
    allLt 18 (fun i => decide ((buildBioOpSlabLP Lsphere baselineCaps zeroOp stocks7).b i =
        (buildBioSlabLP Lsphere baselineCaps stocks7).b i) &&
      allLt 7 (fun j => decide ((buildBioOpSlabLP Lsphere baselineCaps zeroOp stocks7).A i j =
        (buildBioSlabLP Lsphere baselineCaps stocks7).A i j))) = true := by
  decide +kernel
theorem sph0_optimal : checkBioOpSlabOptimal Lsphere baselineCaps zeroOp stocks7 sph0Cert = true := by
  decide +kernel
theorem sph0_value : sph0Cert.primalObj = @@sph0_obj@@ := by decide +kernel
theorem fib_optimal : checkBioOpSlabOptimal Lsphere baselineCaps fibOp stocks7 fibCert = true := by
  decide +kernel
theorem fib_value : fibCert.primalObj = @@fib_obj@@ := by decide +kernel
/-- **Fiber-energy Price of Robustness** over fiber at `0` kcal/g: $@@fib_por_float@@
    per person-day. -/
theorem fib_por : fibCert.primalObj - sph0Cert.primalObj = @@fib_por@@ := by decide +kernel
theorem fib_verified :
    evaluateBioOp Lsphere baselineCaps fibOp (bioRationOf stocks7 (Vec.ofList fibCert.primal)) =
      .verified := by
  decide +kernel
/-- The fiber-robust optimum meets every row for every fiber factor in `[0, 2000]` kcal/kg. -/
theorem fib_compliant :
    BioOpSlabCompliant Lsphere baselineCaps fibOp (bioRationOf stocks7 (Vec.ofList fibCert.primal)) :=
  evaluateBioOp_verified_sound fib_verified

/-! ## 2. Baseline `±2%` portion cliff (`baselineCaps`): Farkas-infeasible -/

def baselineCliffRay : FarkasCert := ⟨@@cliff2_ray@@⟩

theorem baseline_cliff_ray_checks :
    checkFarkasIneq (buildBioOpSlabLP Lsphere baselineCaps op2 stocks7).m
      (buildBioOpSlabLP Lsphere baselineCaps op2 stocks7).n
      (buildBioOpSlabLP Lsphere baselineCaps op2 stocks7).A
      (buildBioOpSlabLP Lsphere baselineCaps op2 stocks7).b baselineCliffRay = true := by
  decide +kernel
/-- Peacetime stocks without the resilient protein cannot clear even `±2%` portions under
    550 µg vitamin A and fiber in `[0, 2000]`. -/
theorem baseline_cliff_no_ration :
    ∀ x : Vec, ¬ BioOpEndpoints Lsphere baselineCaps op2 (bioRationOf stocks7 x) :=
  bioOpSlabLP_farkas_sound baseline_cliff_ray_checks
theorem baseline_cliff_verdict :
    evaluateBioOpWithFarkas Lsphere baselineCaps op2 stocks7 [0, 0, 0, 0, 0, 0, 0]
      baselineCliffRay = .infeasible := by
  decide +kernel
theorem baseline_cliff_active_rows :
    (List.range 18).filter (fun i => decide (baselineCliffRay.ray.getD i 0 ≠ 0)) =
      @@cliff2_rows@@ := by
  decide +kernel

/-! ## 3–4. Resilient reserve (`resilientCaps`) at `±2%` and `±5%` -/

/-- Resilient `±2%` slab optimum: $@@res2_float@@/person-day. -/
def res2Cert : PrimalDualCert := @@res2@@
/-- Resilient `±5%` slab optimum: $@@res5_float@@/person-day. -/
def res5Cert : PrimalDualCert := @@res5@@

theorem res2_optimal : checkBioOpSlabOptimal Lsphere resilientCaps op2 stocks7 res2Cert = true := by
  decide +kernel
theorem res2_value : res2Cert.primalObj = @@res2_obj@@ := by decide +kernel
theorem res5_optimal : checkBioOpSlabOptimal Lsphere resilientCaps op5 stocks7 res5Cert = true := by
  decide +kernel
theorem res5_value : res5Cert.primalObj = @@res5_obj@@ := by decide +kernel
theorem res5_verified :
    evaluateBioOp Lsphere resilientCaps op5 (bioRationOf stocks7 (Vec.ofList res5Cert.primal)) =
      .verified := by
  decide +kernel

/-! ## 5. Resilient `±5%` weighed depot (`resilientDepot`) -/

/-- Resilient `±5%` scale optimum: $@@res5_scale_float@@/person-day. -/
def res5ScaleCert : PrimalDualCert := @@res5_scale@@

theorem res5_scale_optimal :
    checkBioOpScaleOptimal Lsphere resilientCaps op5 stocks7 resilientDepot res5ScaleCert = true := by
  decide +kernel
theorem res5_scale_value : res5ScaleCert.primalObj = @@res5_scale_obj@@ := by decide +kernel
/-- `x j ≥ τ j` on all seven bins and zero on the closed sugar chute. -/
theorem res5_scale_deployable :
    checkBioOpScaleDeployable Lsphere resilientCaps op5 stocks7 resilientDepot res5ScaleCert =
      true := by
  decide +kernel

/-! ## 6. Rescue (`rescueCaps`, legume quarantine) at `±5%` -/

/-- Rescue `±5%` slab optimum: $@@rescue5_float@@/person-day. -/
def rescue5Cert : PrimalDualCert := @@rescue5@@

theorem rescue5_optimal :
    checkBioOpSlabOptimal Lsphere rescueCaps op5 stocks7 rescue5Cert = true := by
  decide +kernel
theorem rescue5_value : rescue5Cert.primalObj = @@rescue5_obj@@ := by decide +kernel

/-! ## 7. Rescue `±10%` portion cliff: Farkas-infeasible -/

def rescueCliffRay : FarkasCert := ⟨@@cliff10_ray@@⟩

theorem rescue_cliff_ray_checks :
    checkFarkasIneq (buildBioOpSlabLP Lsphere rescueCaps op10 stocks7).m
      (buildBioOpSlabLP Lsphere rescueCaps op10 stocks7).n
      (buildBioOpSlabLP Lsphere rescueCaps op10 stocks7).A
      (buildBioOpSlabLP Lsphere rescueCaps op10 stocks7).b rescueCliffRay = true := by
  decide +kernel
theorem rescue_cliff_no_ration :
    ∀ x : Vec, ¬ BioOpEndpoints Lsphere rescueCaps op10 (bioRationOf stocks7 x) :=
  bioOpSlabLP_farkas_sound rescue_cliff_ray_checks
theorem rescue_cliff_verdict :
    evaluateBioOpWithFarkas Lsphere rescueCaps op10 stocks7 [0, 0, 0, 0, 0, 0, 0]
      rescueCliffRay = .infeasible := by
  decide +kernel
theorem rescue_cliff_active_rows :
    (List.range 18).filter (fun i => decide (rescueCliffRay.ray.getD i 0 ≠ 0)) =
      @@cliff10_rows@@ := by
  decide +kernel

/-! ## 8. Full guardbanded resilient scale (`defaultBioOpSpec`, `resilientDepot`) -/

/-- Guardbanded weighed optimum: $@@guard_float@@/person-day. -/
def opScaleCert : PrimalDualCert := @@guard@@

theorem op_scale_optimal :
    checkBioOpScaleOptimal Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot
      opScaleCert = true := by
  decide +kernel
theorem op_scale_value : opScaleCert.primalObj = @@guard_obj@@ := by decide +kernel
/-- Deployable: `x j ≥ τ j` on all seven bins, so `checkBioOpScaleDeployable_implies_depot` turns
    the guardbanded optimum into a passing depot sheet. -/
theorem op_scale_deployable :
    checkBioOpScaleDeployable Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot
      opScaleCert = true := by
  decide +kernel

/-! ## 9. Guardbanded 0.1 kg-grid 1,000-person-day depot sheet -/

/-- Designated guardbanded depot sheet (kg, @@sheet_total@@ kg in all): $@@sheet_float@@
    per person-day.

    **Headroom (one uncertainty axis at a time, Gate 3 `P81-05`).** Against the guarded profile
    (`defaultBioOpSpec`) the sheet survives portions up to `±679/13571` (≈ ±5.003316%, DON
    ceiling binds) and depot tolerances up to `609883/607602 τ` (≈ 1.003754×; the row 3 protein
    share binds, ≈ 4.84 g oil per batch of slack). Against the unbuffered Sphere 2018 planning
    profile (`op5`) it survives portions up to `±1371029/22371029` (≈ ±6.128592%) and tolerances
    up to `7288245/2238694 τ` (≈ 3.255579×; energy binds). The narrow guarded slack is expected
    at a guardbanded LP corner; the purchased margin is the gap to the unbuffered planning
    profile. All of it rests on homogeneous batch mixing (premix and portion uniformity must be
    verified physically before field use). Exact boundary checks live in
    `Phase8_1Regressions.Phase8_1Gate3`. -/
def opGuardDepotSheet : List Rat := @@sheet@@

theorem op_depot_generic_verified :
    evaluateBioOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot
      opGuardDepotSheet = .verified := by
  decide +kernel
theorem op_depot_designated_verified :
    evaluateDesignatedOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot
      opGuardDepotSheet = .verified := by
  decide +kernel
theorem op_depot_cost :
    vsum 7 (fun j => bRowOfFrom (fun _ s => s.costPerKg) 0 stocks7 j *
      Vec.ofList opGuardDepotSheet j) / 1000 = @@sheet_cost@@ := by
  decide +kernel
theorem op_depot_total : vsum 7 (Vec.ofList opGuardDepotSheet) = @@sheet_total@@ := by
  decide +kernel
/-- Worst-corner slacks of the guardbanded sheet against the **unbuffered** Sphere 2018 planning
    profile (`op5`: Sphere 2018, fiber in `[0, 2000]`, `±5%` portions) on rows
    `@@slack_rows@@` (energy, protein share, fat share, lysine, vitamin A, DON, cornmeal cap,
    lentil cap). -/
theorem op_depot_unbuffered_slacks :
    (@@slack_rows@@ : List Nat).map
      (bioOpDepotSlack Lsphere resilientCaps op5 stocks7 resilientDepot opGuardDepotSheet) =
      @@slacks@@ := by
  decide +kernel

/-- **Guardbanded depot soundness.** Every weighing within ±1 kg (cereals, lentils), ±0.2 kg
    (oil, microbial protein) and ±0.02 kg (premix) of the sheet, with the sugar chute closed,
    meets the guardbanded Sphere 2018 profile for every residual-closed COA lot, every
    admissible trace concentration, every fiber energy factor in `[0, 2000]` kcal/kg and every
    recipient portion `α / 1000` with `α ∈ [0.95, 1.05]`. Portions assume homogeneous mixing. -/
theorem op_guard_depot_sound :
    ∀ m : Vec, (∀ j < stocks7.length,
        Vec.ofList opGuardDepotSheet j - resilientDepot.batchPersons * Vec.ofList resilientDepot.taus j ≤
          m j ∧
        m j ≤ Vec.ofList opGuardDepotSheet j +
          resilientDepot.batchPersons * Vec.ofList resilientDepot.taus j) →
      BioOpSlabCompliant Lsphere resilientCaps defaultBioOpSpec
        (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) :=
  checkBioOpDepotBatch_sound (evaluateBioOpDepotBatch_verified_sound op_depot_generic_verified)

/-! ## Frozen guardbanded depot sheet (Tier 3): `Lsphere`, `resilientCaps`, `defaultBioOpSpec`,
`stocks7`, `resilientDepot` -/

/-- Tier 3: certifies **any** valid 0.1 kg-grid sheet over this module's `stocks7`; it is not
    equality to the single vector `opGuardDepotSheet`. `stocks7` is frozen only when this module
    was emitted from `data/biosecurity_ration_stocks.csv` (see the banner); in a custom-emitted
    module it binds the caller's stocks. Names are trimmed of ASCII whitespace only
    (`bioTrimName`, kept reducible for the kernel); Unicode name hygiene is enforced at CSV
    ingestion (`validate_bio_csv`), not on direct records. -/
def checkFrozenOpDepotSheet (masses : List Rat) : Bool :=
  decide (masses.length = 7) &&
    checkDesignatedOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot masses

def evaluateFrozenOpDepotSheet (masses : List Rat) : Verdict :=
  evaluateDesignatedOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot masses

theorem frozen_op_depot_verified : evaluateFrozenOpDepotSheet opGuardDepotSheet = .verified := by
  decide +kernel

theorem checkFrozenOpDepotSheet_sound {masses : List Rat}
    (h : checkFrozenOpDepotSheet masses = true) :
    masses.length = 7 ∧ checkBioOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < stocks7.length,
        Vec.ofList masses j - resilientDepot.batchPersons * Vec.ofList resilientDepot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + resilientDepot.batchPersons * Vec.ofList resilientDepot.taus j) →
      BioOpSlabCompliant Lsphere resilientCaps defaultBioOpSpec
        (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) := by
  simp only [checkFrozenOpDepotSheet, Bool.and_eq_true, decide_eq_true_eq] at h
  have s := checkDesignatedOpDepotBatch_sound h.2
  exact ⟨h.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2⟩

theorem evaluateFrozenOpDepotSheet_verified_sound {masses : List Rat}
    (h : evaluateFrozenOpDepotSheet masses = .verified) : checkFrozenOpDepotSheet masses = true := by
  have hc := evaluateDesignatedOpDepotBatch_verified_sound h
  simp only [checkFrozenOpDepotSheet, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checkDesignatedOpDepotBatch_length hc, hc⟩

/-- The Phase 8 Sphere 2018 sheet fails the unbuffered `±5%` + fiber `[0, 2000]` profile on
    its own depot (`baselineCaps`, `defaultBioDepot`): rows `@@sph_sheet_failed@@`. -/
theorem phase8_sphere_sheet_failed_rows :
    (List.range 18).filter (fun i => decide (bioOpDepotSlack Lsphere baselineCaps op5 stocks7
      defaultBioDepot [51, 349, 1377/10, 237/5, 0, 19/10, 0] i < 0)) = @@sph_sheet_failed@@ := by
  decide +kernel

end RobustFormulation.Phase8_1Witnesses
"""


# ---------------------------------------------------------------------------
# Emission helpers (WR-04, WR-05 + WR-G01): single-pass templates, honest provenance, and
# writes that happen only after rendering succeeded.
# ---------------------------------------------------------------------------

_DATA_DIR = Path(__file__).resolve().parent.parent / "data"
_TEMPLATE_TOKEN = re.compile(r"@@([a-z0-9_]+)@@")


def _fill_template(template: str, tok: dict) -> str:
    """Single-pass `@@name@@` substitution over the template only: substituted text (for
    example a CSV name containing `@@x@@`) is never rescanned. The placeholder set must equal
    the token set exactly."""
    placeholders = set(_TEMPLATE_TOKEN.findall(template))
    if placeholders != set(tok):
        raise ValueError(f"template/token mismatch: missing {sorted(placeholders - set(tok))}, "
                         f"unused {sorted(set(tok) - placeholders)}")
    return _TEMPLATE_TOKEN.sub(lambda m: str(tok[m.group(1)]), template)


# ---------------------------------------------------------------------------
# Option A for custom-CSV emissions (WR-07 + WR-G02, Bryan's Decision 2)
# ---------------------------------------------------------------------------

_DECL_START = re.compile(r"(/--|/-!|def |theorem |end |namespace |open |set_option |section |"
                         r"noncomputable |abbrev |instance |example |@\[)")
_DECL_NAME = re.compile(r"^(def|theorem)\s+([A-Za-z_][\w']*)", re.M)
_FROZEN_DEF = re.compile(r"(check|evaluate)Frozen\w*")


def _decl_chunks(template: str) -> list:
    """Split a Lean template into top-level chunks: one declaration with its doc comment, or one
    standalone comment/command. Nested block comments are tracked so commented text never
    starts a chunk."""
    chunks, cur, depth, doc_open = [], [], 0, False
    for line in template.split("\n"):
        starts = depth == 0 and _DECL_START.match(line) is not None
        if starts and cur and not doc_open:
            chunks.append(cur)
            cur = []
        if depth == 0 and line.startswith("/--"):
            doc_open = True
        elif starts and line.startswith(("def ", "theorem ")):
            doc_open = False
        cur.append(line)
        depth += line.count("/-") - line.count("-/")
        if depth < 0:
            raise ValueError("unbalanced block comment in template")
    if cur:
        chunks.append(cur)
    return ["\n".join(c) for c in chunks]


def _rename(text: str, mapping: dict) -> str:
    if not mapping:
        return text
    pat = re.compile(r"(?<![\w'.])(" + "|".join(re.escape(k) for k in
                                               sorted(mapping, key=len, reverse=True)) + r")(?![\w'])")
    return pat.sub(lambda m: mapping[m.group(1)], text)


def _split_doc(chunk: str) -> tuple:
    """`(doc, rest)` for a chunk that opens with a `/-- ... -/` doc comment."""
    if not chunk.startswith("/--"):
        return "", chunk
    end = chunk.index("-/") + 2
    return chunk[:end], chunk[end:].lstrip("\n")


def option_a_template(template: str, data_name: str, data_type: str, contract: str) -> str:
    """Rewrite a Phase 6-8.1 template for a CUSTOM CSV (Option A). Every
    `checkFrozen*`/`evaluateFrozen*` definition and its `*_sound` theorems are re-bound to
    `canonical<Data>`, an independent copy of the frozen benchmark rows (`@@canonical_rows@@`),
    so a custom module's `Frozen*` symbols agree with the Python `check_frozen_*` mirrors. A
    `Custom*` twin of every frozen definition and theorem is bound to the caller rows
    `data_name`. Instance theorems (`frozen_*`, verified on this module's own sheets) are kept
    only in their `custom_*` form. Canonical CSVs never use this rewrite, so their output stays
    byte-identical."""
    canon = "canonical" + data_name[0].upper() + data_name[1:]
    chunks = _decl_chunks(template)
    names = [(_DECL_NAME.search(c).groups() if _DECL_NAME.search(c) else (None, None)) for c in chunks]
    for c in chunks:
        if len(_DECL_NAME.findall(c)) > 1:
            raise ValueError("template chunk holds more than one declaration")
    frozen_defs = {n for k, n in names if k == "def" and n and _FROZEN_DEF.fullmatch(n)}
    if not frozen_defs:
        raise ValueError("template defines no Frozen checks")
    ref = re.compile(r"(?<![\w'.])(" + "|".join(sorted(frozen_defs)) + r")(?![\w'])")
    related = [(k, n) if n and (n in frozen_defs or (k == "theorem" and ref.search(c))) else None
               for c, (k, n) in zip(chunks, names)]
    custom = {n: n.replace("Frozen", "Custom").replace("frozen_", "custom_")
              for r in related if r for n in [r[1]]}
    if len(set(custom.values())) != len(custom) or any(n == m for n, m in custom.items()):
        raise ValueError("Custom names are not distinct")
    out, inserted = [], False
    for c, r in zip(chunks, related):
        if r is None:
            out.append(c)
            continue
        kind, name = r
        if not inserted:
            out.append(
                f"/-! ## Option A (WR-07 + WR-G02): this module was emitted from a CUSTOM CSV.\n"
                f"Every `Frozen*` check below is bound to `{canon}`, an independent copy of the "
                f"frozen\nbenchmark rows `{contract}`, never to this module's caller rows "
                f"`{data_name}`. Each `Custom*`\ntwin is bound to `{data_name}` and is NOT the "
                f"frozen Tier 3 benchmark. -/\n\n"
                f"/-- The frozen benchmark rows (`{contract}`), independent of the caller CSV. -/\n"
                f"def {canon} : {data_type} := [\n  @@canonical_rows@@]\n")
            inserted = True
        doc, body = _split_doc(c)
        if kind == "def" or name.endswith("_sound"):
            what = "check" if kind == "def" else "theorem"
            out.append(f"/-- Frozen Tier 3 {what} bound to `{canon}` (Option A). -/\n"
                       + _rename(body, {data_name: canon}))
        twin_doc = (f"/-- Custom-CSV twin of `{name}`, bound to the caller rows `{data_name}`; "
                    f"NOT the frozen benchmark. -/\n") if (kind == "def" or name.endswith("_sound")) \
            else (re.sub(r"\bfrozen\b", "custom-CSV", doc) + "\n" if doc else "")
        out.append(twin_doc + _rename(body, custom))
    if not inserted:
        raise ValueError("no Frozen declarations found")
    new = "\n".join(out)
    if set(_TEMPLATE_TOKEN.findall(new)) != set(_TEMPLATE_TOKEN.findall(template)) | {"canonical_rows"}:
        raise ValueError("Option A rewrite changed the placeholder set")
    return new


def _lean_comment_text(s: str) -> str:
    """Text safe inside one `--` Lean line comment: line breaks and other non-printable
    characters become `?`."""
    return "".join(ch if ch.isprintable() else "?" for ch in str(s))


def _as_path(path):
    """Keep duck-typed sources and sinks (anything with `.open`) as they are."""
    return path if hasattr(path, "open") else Path(path)


def _read_text(path):
    try:
        with _as_path(path).open("r", encoding="utf-8", newline="") as handle:
            return handle.read()
    except OSError:
        return None


def csv_provenance(csv_path: Path, canonical_name: str, contract_ok=None,
                   contract_name: str = "") -> str:
    """Banner source for a generated module (WR-05 + WR-G01). The canonical path is reported
    only when the source text equals the canonical CSV exactly (and, where a frozen data
    contract exists, the parsed rows match it). Otherwise the banner names the caller file and
    says CUSTOM CSV, or, for a contract-equal file with different text, the data contract."""
    canon_rel = f"data/{canonical_name}"
    raw = _read_text(csv_path)
    exact = raw is not None and raw == _read_text(_DATA_DIR / canonical_name)
    if exact and contract_ok is not False:
        return canon_rel
    name = _lean_comment_text(_as_path(csv_path).name)
    if contract_ok:
        return f"{name} (matches {contract_name} data contract; source differs from {canon_rel})"
    return f"{name} (CUSTOM CSV, differs from {canon_rel})"


def _write_text(path: Path, text: str) -> None:
    with _as_path(path).open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(text)


def run_pipeline(csv_path: Path, emit: Path) -> dict:
    """Render, then write `emit` only after every check passed (see `render_phase1`)."""
    text, out = render_phase1(csv_path)
    _write_text(emit, text)
    return out


def run_pipeline_phase4(csv_path: Path, emit: Path) -> dict:
    """Render, then write `emit` only after every check passed (see `render_phase4`)."""
    text, out = render_phase4(csv_path)
    _write_text(emit, text)
    return out


def run_pipeline_phase5(csv_path: Path, emit: Path, v1_csv: Path = Path("data/sausage_ingredients.csv")) -> dict:
    """Render, then write `emit` only after every check passed (see `render_phase5`)."""
    text, out = render_phase5(csv_path, v1_csv)
    _write_text(emit, text)
    return out


def run_pipeline_phase6(csv_path: Path, emit: Path) -> dict:
    """Render, then write `emit` only after every check passed (see `render_phase6`)."""
    text, out = render_phase6(csv_path)
    _write_text(emit, text)
    return out


def run_pipeline_phase7(csv_path: Path, emit: Path) -> dict:
    """Render, then write `emit` only after every check passed (see `render_phase7`)."""
    text, out = render_phase7(csv_path)
    _write_text(emit, text)
    return out


def run_pipeline_phase8(csv_path: Path, emit: Path) -> dict:
    """Render, then write `emit` only after every check passed (see `render_phase8`)."""
    text, out = render_phase8(csv_path)
    _write_text(emit, text)
    return out


def run_pipeline_phase8_1(csv_path: Path, emit: Path) -> dict:
    """Render, then write `emit` only after every check passed (see `render_phase8_1`)."""
    text, out = render_phase8_1(csv_path)
    _write_text(emit, text)
    return out


def _validate_all(pairs) -> bool:
    """Validate every active CSV (WR-04); report each failure, never stop at the first."""
    ok = True
    for path, validator, label in pairs:
        try:
            rows = validator(path)
        except (ValueError, OSError, ArithmeticError) as exc:
            print(f"Invalid {label} CSV {path}: {exc}", file=sys.stderr)
            ok = False
            continue
        print(f"Validated {len(rows)} {label} rows in {path}.")
    return ok


def _stage_and_write(outputs) -> None:
    """Write every rendered output through a sibling temporary file, then replace the targets,
    so a failed write leaves earlier targets untouched as far as the OS allows."""
    import os
    import tempfile
    staged = []
    try:
        for path, text in outputs:
            path = Path(path)
            fd, tmp = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp",
                                       dir=str(path.parent if str(path.parent) else "."))
            with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
                handle.write(text)
            staged.append((tmp, path))
        for tmp, path in staged:
            os.replace(tmp, path)
        staged = []
    finally:
        for tmp, _ in staged:
            try:
                os.remove(tmp)
            except OSError:
                pass


def main(argv=None) -> int:
    """CLI. Atomic across every `--emit*` flag (WR-04): all active CSVs are validated, duplicate
    destinations are rejected, and every requested module is rendered and checked in memory
    before any output file is opened."""
    parser = argparse.ArgumentParser(
        description="Validate ingredient COA intervals, solve the robust sausage LP, emit Lean witnesses."
    )
    parser.add_argument("--csv", type=Path, default=Path("data/sausage_ingredients.csv"),
                        help="Path to ingredient COA interval CSV.")
    parser.add_argument("--validate-csv", action="store_true",
                        help="Validate every active CSV (stdlib only) and exit.")
    parser.add_argument("--emit", type=Path, default=Path("RobustFormulation/Witnesses.lean"),
                        help="Output path for the generated Lean 4 witness module.")
    parser.add_argument("--emit-phase4", type=Path, default=None, metavar="PATH",
                        help="Also emit the Phase 4 coupled witness module (Phase4Witnesses.lean).")
    parser.add_argument("--emit-phase5", type=Path, default=None, metavar="PATH",
                        help="Also emit the Phase 5 slab/margin/scale witness module from "
                             "data/sausage_ingredients_p5.csv (Phase5Witnesses.lean).")
    parser.add_argument("--csv-p5", type=Path, default=None,
                        help="Path to the Phase 5 residual CSV (default data/sausage_ingredients_p5.csv).")
    parser.add_argument("--emit-phase6", type=Path, default=None, metavar="PATH",
                        help="Also emit the Phase 6 dairy witness module from "
                             "data/dairy_streams.csv (Phase6Witnesses.lean).")
    parser.add_argument("--csv-dairy", type=Path, default=None,
                        help="Path to the Phase 6 dairy stream CSV (default data/dairy_streams.csv).")
    parser.add_argument("--emit-phase7", type=Path, default=None, metavar="PATH",
                        help="Also emit the Phase 7 CPG labeling witness module from "
                             "data/cpg_bar_ingredients.csv (Phase7Witnesses.lean).")
    parser.add_argument("--csv-cpg", type=Path, default=None,
                        help="Path to the Phase 7 CPG bar ingredient CSV "
                             "(default data/cpg_bar_ingredients.csv).")
    parser.add_argument("--emit-phase8", type=Path, default=None, metavar="PATH",
                        help="Also emit the Phase 8 biosecurity ration witness module from "
                             "data/biosecurity_ration_stocks.csv (Phase8Witnesses.lean).")
    parser.add_argument("--csv-bio", type=Path, default=None,
                        help="Path to the Phase 8 / 8.1 biosecurity depot stock CSV "
                             "(default data/biosecurity_ration_stocks.csv).")
    parser.add_argument("--emit-phase8-1", type=Path, default=None, metavar="PATH",
                        help="Also emit the Phase 8.1 operational guardband witness module from "
                             "data/biosecurity_ration_stocks.csv (Phase8_1Witnesses.lean).")
    args = parser.parse_args(argv)

    csv_p5 = args.csv_p5 if args.csv_p5 is not None else P5_CSV
    csv_dairy = args.csv_dairy if args.csv_dairy is not None else DAIRY_CSV
    csv_cpg = args.csv_cpg if args.csv_cpg is not None else CPG_CSV
    csv_bio = args.csv_bio if args.csv_bio is not None else BIO_CSV

    # Active CSVs: the base CSV always, plus every CSV named explicitly or needed by an emit flag.
    active = [(args.csv, validate_csv, "ingredient")]
    if args.emit_phase5 is not None or args.csv_p5 is not None:
        active.append((csv_p5, validate_p5_csv, "Phase 5 ingredient"))
    if args.emit_phase6 is not None or args.csv_dairy is not None:
        active.append((csv_dairy, validate_dairy_csv, "dairy stream"))
    if args.emit_phase7 is not None or args.csv_cpg is not None:
        active.append((csv_cpg, validate_cpg_csv, "CPG ingredient"))
    if args.emit_phase8 is not None or args.emit_phase8_1 is not None or args.csv_bio is not None:
        active.append((csv_bio, validate_bio_csv, "biosecurity stock"))
    if not _validate_all(active):
        return 1
    if args.validate_csv:
        return 0

    jobs = [("phase1", args.emit, lambda: render_phase1(args.csv))]
    if args.emit_phase4 is not None:
        jobs.append(("phase4", args.emit_phase4, lambda: render_phase4(args.csv)))
    if args.emit_phase5 is not None:
        jobs.append(("phase5", args.emit_phase5, lambda: render_phase5(csv_p5, v1_csv=args.csv)))
    if args.emit_phase6 is not None:
        jobs.append(("phase6", args.emit_phase6, lambda: render_phase6(csv_dairy)))
    if args.emit_phase7 is not None:
        jobs.append(("phase7", args.emit_phase7, lambda: render_phase7(csv_cpg)))
    if args.emit_phase8 is not None:
        jobs.append(("phase8", args.emit_phase8, lambda: render_phase8(csv_bio)))
    if args.emit_phase8_1 is not None:
        jobs.append(("phase8_1", args.emit_phase8_1, lambda: render_phase8_1(csv_bio)))
    targets = [Path(path).resolve() for _, path, _ in jobs]
    if len(set(targets)) != len(targets):
        print("Duplicate output destinations: every --emit* flag needs its own path.",
              file=sys.stderr)
        return 1

    try:
        import numpy  # noqa: F401
        import scipy.optimize  # noqa: F401
    except ImportError as exc:
        print(f"Solve mode requires scipy and numpy ({exc}).", file=sys.stderr)
        return 1

    rendered = {}
    for name, path, render in jobs:
        try:
            rendered[name] = (path,) + render()
        except (ValueError, ArithmeticError) as exc:
            print(f"{name}: {exc} (no output file was written)", file=sys.stderr)
            return 1
    _stage_and_write([(path, text) for path, text, _ in rendered.values()])

    out = rendered["phase1"][2]
    print(f"Robust optimum  {out['robust_obj']} = {float(out['robust_obj']):.6f} $/kg")
    print(f"Nominal optimum {out['nominal_obj']} = {float(out['nominal_obj']):.6f} $/kg")
    print(f"Price of Robustness {out['por']} = {float(out['por']):.6f} $/kg")
    print(f"Case B violated conjunct index: {out['violated_conjunct']}")
    print(f"Wrote {args.emit}")
    if "phase4" in rendered:
        path, _, p4 = rendered["phase4"]
        print(f"Coupled optimum {p4['coupled_obj']} = {float(p4['coupled_obj']):.6f} $/kg")
        print(f"Coupled Price of Robustness {p4['por']} = {float(p4['por']):.6f} $/kg")
        print(f"Saved vs v1 box {p4['saving']} = {float(p4['saving']):.6f} $/kg")
        print(f"Wrote {path}")
        print(f"WARNING: {ROUNDING_WARNING}")
    if "phase5" in rendered:
        path, _, p5 = rendered["phase5"]
        for key in ("slab_obj", "rescue_obj", "s1_obj", "b1_cost", "s2_obj", "b2_cost"):
            print(f"Phase 5 {key} {p5[key]} = {float(p5[key]):.6f} $/kg")
        print(f"Wrote {path}")
    if "phase6" in rendered:
        path, _, p6 = rendered["phase6"]
        for key in ("nominal_obj", "box_obj", "slab_obj", "saving", "scale_obj", "silo_cost",
                    "case_b_fat"):
            print(f"Phase 6 {key} {p6[key]} = {float(p6[key]):.6f}")
        print(f"Wrote {path}")
    if "phase7" in rendered:
        path, _, p7 = rendered["phase7"]
        for key in ("nominal_obj", "box_obj", "slab_obj", "saving", "tight_obj", "scale_obj",
                    "batch_cost", "worst_protein", "b1_fiber", "b2_fiber"):
            print(f"Phase 7 {key} {p7[key]} = {float(p7[key]):.6f}")
        print(f"Wrote {path}")
    if "phase8" in rendered:
        path, _, p8 = rendered["phase8"]
        for key in ("nominal_obj", "box_obj", "slab_obj", "saving", "tight_obj", "rescue_obj",
                    "shock_cost", "mass_obj", "scale_obj", "sheet_cost", "worst_don"):
            print(f"Phase 8 {key} {p8[key]} = {float(p8[key]):.6f}")
        print(f"Wrote {path}")
    if "phase8_1" in rendered:
        path, _, p81 = rendered["phase8_1"]
        for key in ("fib_obj", "fib_por", "res2_obj", "res5_obj", "res5_scale_obj", "rescue5_obj",
                    "guard_obj", "sheet_cost"):
            print(f"Phase 8.1 {key} {p81[key]} = {float(p81[key]):.6f}")
        print(f"Phase 8.1 cliffs: baseline +/-2% rows {p81['cliff2_rows']}, "
              f"rescue +/-10% rows {p81['cliff10_rows']}")
        print(f"Wrote {path}")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
