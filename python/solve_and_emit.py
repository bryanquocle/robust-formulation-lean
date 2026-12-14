#!/usr/bin/env python3
"""
Phase 3 pipeline entry point: loads COA ingredient interval CSVs, validates
interval consistency (stdlib only), and—once scipy/numpy are installed—solves
the nominal & box-robust LPs via HiGHS to emit Lean 4 Rat certificates.
"""

from __future__ import annotations

import argparse
import csv
from decimal import Decimal, InvalidOperation
from pathlib import Path
import sys

COMPONENTIAL_FIELDS = ("fat", "moisture", "protein", "salt")
VALID_ROLES = {"skeletal_meat", "poultry_meat", "water_ice", "binder_spi", "salt", "seasoning"}
VALID_PROTEIN_GROUPS = {"group1", "group2", "none"}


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

    if errors:
        raise ValueError("CSV validation failed:\n  " + "\n  ".join(errors))

    return rows


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Validate ingredient COA intervals and solve robust sausage LP."
    )
    parser.add_argument(
        "--csv",
        type=Path,
        default=Path("data/sausage_ingredients.csv"),
        help="Path to ingredient COA interval CSV.",
    )
    parser.add_argument(
        "--validate-csv",
        action="store_true",
        help="Validate CSV interval bounds using stdlib only and exit.",
    )
    parser.add_argument(
        "--emit",
        type=Path,
        default=Path("RobustFormulation/Witnesses.lean"),
        help="Output path for generated Lean 4 witness module (Phase 3).",
    )
    args = parser.parse_args()

    rows = validate_csv(args.csv)
    print(f"Validated {len(rows)} ingredient rows in {args.csv} (exact Decimal, 0 <= min <= nom <= max <= 1).")

    if args.validate_csv:
        return 0

    try:
        import numpy  # noqa: F401
        import scipy.optimize  # noqa: F401
    except ImportError as exc:
        print(
            f"Solve mode requires scipy and numpy ({exc}).\n"
            "Install them first with:\n"
            "  pip install -r python/requirements.txt",
            file=sys.stderr,
        )
        return 1

    print(
        f"Phase 3 solver -> {args.emit} emitter is staged for implementation "
        "once Phase 2 Lean theorems compile."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
