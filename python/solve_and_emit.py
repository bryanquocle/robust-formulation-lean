#!/usr/bin/env python3
"""
Phase 3 pipeline entry point: loads COA ingredient interval CSVs, validates
interval consistency (stdlib only), and—once scipy/numpy are installed—solves
the nominal & box-robust LPs via HiGHS to emit Lean 4 Rat certificates.
"""

from __future__ import annotations

import argparse
import csv
from pathlib import Path
import sys

COMPONENTIAL_FIELDS = ("fat", "moisture", "protein", "salt")
VALID_ROLES = {"skeletal_meat", "water_ice", "binder_spi", "salt", "seasoning"}
VALID_PROTEIN_GROUPS = {"group1", "group2", "none"}


def validate_csv(csv_path: Path) -> list[dict[str, str]]:
    if not csv_path.exists():
        raise FileNotFoundError(f"Ingredient CSV not found: {csv_path}")

    with csv_path.open("r", encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        rows = list(reader)

    if not rows:
        raise ValueError(f"Ingredient CSV is empty: {csv_path}")

    errors: list[str] = []
    for idx, row in enumerate(rows, start=2):
        name = row.get("ingredient", f"<row {idx}>")
        role = row.get("role", "").strip()
        if role not in VALID_ROLES:
            errors.append(f"Row {idx} ({name}): invalid role={role!r}")
        pgroup = row.get("protein_group", "").strip()
        if pgroup not in VALID_PROTEIN_GROUPS:
            errors.append(f"Row {idx} ({name}): invalid protein_group={pgroup!r}")
        cost = float(row["cost_per_kg"])
        if cost < 0:
            errors.append(f"Row {idx} ({name}): negative cost_per_kg={cost}")
        for field in COMPONENTIAL_FIELDS:
            lo = float(row[f"{field}_min"])
            nom = float(row[f"{field}_nom"])
            hi = float(row[f"{field}_max"])
            if not (0.0 <= lo <= nom <= hi <= 1.0):
                errors.append(
                    f"Row {idx} ({name}) {field}: invalid bounds "
                    f"[{lo}, {nom}, {hi}]"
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
    print(f"Validated {len(rows)} ingredient rows in {args.csv} (all min <= nom <= max).")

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
