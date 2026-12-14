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
from dataclasses import dataclass, replace
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path
import sys

COMPONENTIAL_FIELDS = ("fat", "moisture", "protein", "salt")
VALID_ROLES = {"skeletal_meat", "poultry_meat", "water_ice", "binder_spi", "salt", "seasoning"}
VALID_PROTEIN_GROUPS = {"group1", "group2", "none"}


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


def validate_csv(csv_path: Path) -> list[dict[str, str]]:
    if not csv_path.exists():
        raise FileNotFoundError(f"Ingredient CSV not found: {csv_path}")

    with csv_path.open("r", encoding="utf-8", newline="") as handle:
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

LEAN_ROLE = {
    "skeletal_meat": "skeletalMeat",
    "poultry_meat": "poultryMeat",
    "water_ice": "waterIce",
    "binder_spi": "binderSPI",
    "salt": "salt",
    "seasoning": "seasoning",
}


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


def role_ind(role: str, ing: Ingredient) -> Fraction:
    return Fraction(1) if ing.role == role else Fraction(0)


ROBUST_M = 22


def robust_rows(lim: Limits, ings: list[Ingredient]) -> list[tuple[list[Fraction], Fraction]]:
    """Exact mirror of Lean `robustRow` (row i: rhs <= sum_j coeff_j * x_j)."""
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
        rows.append(row(lambda i: -upper("fat", i), -(lim.max_fat * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: -upper("branch1", i), -(1 + (L - 1) * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: -upper("branch2", i), -(1 + (L - 1 + 4 * g) * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: lower("protein", i), lim.min_protein * y))
    for y in (lo, hi):
        rows.append(row(lambda i: lower("salt", i), lim.min_salt * y))
    for y in (lo, hi):
        rows.append(row(lambda i: -upper("salt", i), -(lim.max_salt * y)))
    for y in (lo, hi):
        rows.append(row(lambda i: lower("moisture", i), 1 - y))
    assert len(rows) == ROBUST_M
    return rows


@dataclass(frozen=True)
class LP:
    """min c.x  s.t.  A x >= b,  x >= 0 (Lean `LPData`)."""

    A: list[list[Fraction]]
    b: list[Fraction]
    c: list[Fraction]


def build_robust_lp(lim: Limits, ings: list[Ingredient]) -> LP:
    rows = robust_rows(lim, ings)
    return LP([r[0] for r in rows], [r[1] for r in rows], [i.cost for i in ings])


def nominal_ingredient(ing: Ingredient) -> Ingredient:
    f, w, p, s = ing.nominal
    return replace(ing, fat=(f, f), moisture=(w, w), protein=(p, p), salt=(s, s))


def build_nominal_lp(lim: Limits, ings: list[Ingredient], y_nom: Fraction) -> LP:
    return build_robust_lp(replace(lim, y_lo=y_nom, y_hi=y_nom), [nominal_ingredient(i) for i in ings])


def dot(u, v) -> Fraction:
    return sum((Fraction(a) * Fraction(b) for a, b in zip(u, v)), Fraction(0))


def mat_vec(A, x):
    return [dot(row, x) for row in A]


def vec_mat(y, A, n):
    return [sum((y[i] * A[i][j] for i in range(len(A))), Fraction(0)) for j in range(n)]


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
    x: list[Fraction]
    y: list[Fraction]
    obj: Fraction


def check_primal_dual(lp: LP, cert: Certificate) -> bool:
    """Exact mirror of Lean `checkPrimalDual` with epsilon = 0."""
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


def exact_vertex(lp: LP, res, tol: float = 1e-7) -> Certificate:
    """Rebuild the exact optimal vertex and dual from HiGHS's active basis, then verify."""
    n, m = len(lp.c), len(lp.b)
    xf = list(res.x)
    duals = [-float(v) for v in res.ineqlin.marginals]  # y = -marginals >= 0
    basic = [j for j in range(n) if xf[j] > tol]
    slack = [sum(float(lp.A[i][j]) * xf[j] for j in range(n)) - float(lp.b[i]) for i in range(m)]
    active = sorted((i for i in range(m) if abs(slack[i]) <= tol), key=lambda i: -duals[i])
    chosen: list[int] = []
    for i in active:
        cand = chosen + [i]
        if rank([[lp.A[r][j] for j in basic] for r in cand]) == len(cand):
            chosen = cand
        if len(chosen) == len(basic):
            break
    if len(chosen) != len(basic):
        raise ValueError(f"degenerate basis: {len(chosen)} independent active rows for {len(basic)} basics")
    xb = solve_square([[lp.A[r][j] for j in basic] for r in chosen], [lp.b[r] for r in chosen])
    x = [Fraction(0)] * n
    for j, v in zip(basic, xb):
        x[j] = v
    # dual: (A_RB)^T y_R = c_B, y zero elsewhere
    yr = solve_square([[lp.A[r][j] for r in chosen] for j in basic], [lp.c[j] for j in basic])
    y = [Fraction(0)] * m
    for r, v in zip(chosen, yr):
        y[r] = v
    cert = Certificate(x, y, dot(lp.c, x))
    if not check_primal_dual(lp, cert):
        raise ValueError("exact certificate reconstruction failed verification")
    return cert


def farkas_ray(lp: LP, tol: float = 1e-9) -> list[Fraction]:
    """Exact inequality-form Farkas ray: y >= 0, y^T A <= 0, y^T b > 0 (Lean `checkFarkasIneq`).

    Found as a vertex of  max b.y  s.t.  A^T y <= 0,  1.y <= 1,  y >= 0,  rebuilt exactly."""
    n, m = len(lp.c), len(lp.b)
    # in "min c.z s.t. G z >= h" form over z = y
    G = [[-lp.A[i][j] for i in range(m)] for j in range(n)] + [[Fraction(-1)] * m]
    h = [Fraction(0)] * n + [Fraction(-1)]
    aux = LP(G, h, [-v for v in lp.b])
    res = highs(aux)
    if res.status != 0 or res.fun > -tol:
        raise ValueError("no Farkas ray: the robust LP looks feasible")
    yf = list(res.x)
    basic = [i for i in range(m) if yf[i] > tol]
    slack = [sum(float(G[k][i]) * yf[i] for i in range(m)) - float(h[k]) for k in range(len(G))]
    active = [k for k in range(len(G)) if abs(slack[k]) <= 1e-7]
    chosen: list[int] = []
    for k in active:
        cand = chosen + [k]
        if rank([[G[r][i] for i in basic] for r in cand]) == len(cand):
            chosen = cand
        if len(chosen) == len(basic):
            break
    yb = solve_square([[G[r][i] for i in basic] for r in chosen], [h[r] for r in chosen])
    y = [Fraction(0)] * m
    for i, v in zip(basic, yb):
        y[i] = v
    if not check_farkas_ineq(lp, y):
        raise ValueError("exact Farkas ray failed verification")
    return y


def check_farkas_ineq(lp: LP, y: list[Fraction]) -> bool:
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


def adversarial_lot(lim: Limits, ings, x):
    """Search box corners for a lot + yield that breaks 319.180(a) fat (conjunct 6) or
    fat + added water (conjunct 7, 318.22(b))."""
    corners = []
    for p_g2 in (0, 1):  # group-2 protein at lo / hi
        comps = []
        for i in ings:
            p = i.protein[1] if (i.group == "group2" and p_g2) else i.protein[0]
            comps.append((i.fat[1], i.moisture[1], p, i.salt[0]))
        corners.append(comps)
    for target in (6, 7):
        for comps in corners:
            for Y in (lim.y_lo, lim.y_hi):
                conj = compliance_conjuncts(lim, ings, x, comps, Y)
                if not conj[target]:
                    return comps, Y, target
    raise ValueError("no adversarial corner violates fat or fat + added water")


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


def widen(ings: list[Ingredient]) -> list[Ingredient]:
    """Case C: protein COA lower bounds widened on both meats (supplier variance)."""
    out = []
    for i in ings:
        if i.name == "beef_80_20":
            i = replace(i, protein=(Fraction(8, 100), i.protein[1]))
        elif i.name == "pork_50_50":
            i = replace(i, protein=(Fraction(5, 100), i.protein[1]))
        out.append(i)
    return out


def run_pipeline(csv_path: Path, emit: Path) -> dict:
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

    caseD = [Fraction(0), Fraction(0), Fraction(768, 1000), Fraction(20, 100), Fraction(17, 1000),
             Fraction(15, 1000)]
    names = [i.name for i in ings]
    if names != ["beef_80_20", "pork_50_50", "water_ice", "soy_protein_isolate", "salt", "seasoning_cure"]:
        raise ValueError(f"unexpected CSV ingredient order: {names}")

    conj_path = ".2" * conj + ".1"
    conj_label = {6: "finished fat <= 30% (9 CFR 319.180(a))",
                  7: "fat + added water <= 40% (9 CFR 319.180(a), 318.22(b))"}[conj]
    text = LEAN_TEMPLATE.format(
        ings=",\n  ".join(lean_ing(i) for i in ings),
        noms=", ".join(lean_comp(i.nominal) for i in ings),
        ynom=q(y_nom), robust=lean_cert(robust), nominal=lean_cert(nominal), por=q(por),
        por_float=f"{float(por):.6f}", robust_float=f"{float(robust.obj):.6f}",
        nominal_float=f"{float(nominal.obj):.6f}",
        lot=", ".join(lean_comp(c) for c in lot), yadv=q(y_adv), conj_path=conj_path,
        conj_label=conj_label,
        wide=",\n  ".join(lean_ing(i) for i in wide), ray=qlist(ray),
        caseD=qlist(caseD), t_row=t_row, t_col=pork, t_val=q(t_val), tampered=lean_cert(tampered),
        m=ROBUST_M, n=n,
    )
    with emit.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(text)
    return {"robust_obj": robust.obj, "nominal_obj": nominal.obj, "por": por,
            "violated_conjunct": conj, "robust_x": robust.x, "nominal_x": nominal.x,
            "ray": ray, "tampered_x": tampered.x}


LEAN_TEMPLATE = '''-- GENERATED by python/solve_and_emit.py from data/sausage_ingredients.csv. Do not edit by hand.
-- HiGHS picks the basis; every number below is an exact rational rebuilt from that basis,
-- checked in Python, and re-checked here by the Lean kernel (`decide +kernel`).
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

/-! ## Case A: robust optimum, nominal optimum, exact Price of Robustness (epsilon = 0) -/

/-- Robust optimum: ${robust_float}/kg. -/
def robustCert : PrimalDualCert := {robust}
/-- Nominal optimum: ${nominal_float}/kg. -/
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

/-- **Price of Robustness** = robust optimum - nominal optimum = ${por_float}/kg (exact). -/
theorem caseA_price_of_robustness : robustCert.primalObj - nominalCert.primalObj = {por} := by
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

/-- The lot breaks {conj_label}. -/
theorem caseB_not_compliant : ¬ Compliant L nominalBlend advLot advY := by
  intro h
  simp only [Compliant] at h
  exact absurd h{conj_path} (by decide +kernel)

/-! ## Case C: widened COA variance, verified Farkas ray on the canonical LP -/

/-- Meat protein lower bounds widened (beef 0.08, pork 0.05). -/
def widened : List IngredientBox := [
  {wide}]

def caseCRay : FarkasCert := ⟨{ray}⟩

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


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Validate ingredient COA intervals, solve the robust sausage LP, emit Lean witnesses."
    )
    parser.add_argument("--csv", type=Path, default=Path("data/sausage_ingredients.csv"),
                        help="Path to ingredient COA interval CSV.")
    parser.add_argument("--validate-csv", action="store_true",
                        help="Validate the CSV (stdlib only) and exit.")
    parser.add_argument("--emit", type=Path, default=Path("RobustFormulation/Witnesses.lean"),
                        help="Output path for the generated Lean 4 witness module.")
    args = parser.parse_args()

    rows = validate_csv(args.csv)
    print(f"Validated {len(rows)} ingredient rows in {args.csv} (exact Decimal, 0 <= min <= nom <= max <= 1).")
    if args.validate_csv:
        return 0

    try:
        import numpy  # noqa: F401
        import scipy.optimize  # noqa: F401
    except ImportError as exc:
        print(f"Solve mode requires scipy and numpy ({exc}).", file=sys.stderr)
        return 1

    out = run_pipeline(args.csv, args.emit)
    print(f"Robust optimum  {out['robust_obj']} = {float(out['robust_obj']):.6f} $/kg")
    print(f"Nominal optimum {out['nominal_obj']} = {float(out['nominal_obj']):.6f} $/kg")
    print(f"Price of Robustness {out['por']} = {float(out['por']):.6f} $/kg")
    print(f"Case B violated conjunct index: {out['violated_conjunct']}")
    print(f"Wrote {args.emit}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
