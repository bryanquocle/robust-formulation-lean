"""Stdlib unit checks for RT-08 CSV ingestion. Run: python -m unittest python/test_solve_and_emit.py"""

from __future__ import annotations

import csv
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from solve_and_emit import validate_csv  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
GOOD_CSV = REPO / "data" / "sausage_ingredients.csv"


def write_variant(edit) -> Path:
    with GOOD_CSV.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        fields = reader.fieldnames
        rows = list(reader)
    rows = edit(rows)
    tmp = Path(tempfile.mkdtemp()) / "variant.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    return tmp


def set_field(row: int, field: str, value: str):
    def edit(rows):
        rows[row][field] = value
        return rows
    return edit


class CsvIngestion(unittest.TestCase):
    def test_valid_csv_passes(self):
        self.assertEqual(len(validate_csv(GOOD_CSV)), 6)

    def test_float_rounding_nominal_above_max_rejected(self):
        # beef fat: 0.20000000000000001 / 0.20 / 0.20 (nom > max only under exact parsing)
        def edit(rows):
            rows[0]["fat_min"], rows[0]["fat_nom"], rows[0]["fat_max"] = "0.20", "0.20000000000000001", "0.20"
            return rows
        with self.assertRaisesRegex(ValueError, "invalid bounds"):
            validate_csv(write_variant(edit))

    def test_nan_cost_rejected(self):
        with self.assertRaisesRegex(ValueError, "non-finite"):
            validate_csv(write_variant(set_field(0, "cost_per_kg", "NaN")))

    def test_infinite_fraction_rejected(self):
        with self.assertRaisesRegex(ValueError, "non-finite"):
            validate_csv(write_variant(set_field(0, "fat_max", "Infinity")))

    def test_junk_number_rejected(self):
        with self.assertRaisesRegex(ValueError, "not a number"):
            validate_csv(write_variant(set_field(0, "protein_nom", "0.1.7")))

    def test_negative_cost_rejected(self):
        with self.assertRaisesRegex(ValueError, "negative cost"):
            validate_csv(write_variant(set_field(2, "cost_per_kg", "-0.01")))

    def test_fraction_above_one_rejected(self):
        with self.assertRaisesRegex(ValueError, "invalid bounds"):
            validate_csv(write_variant(set_field(2, "moisture_max", "1.0000001")))

    def test_duplicate_name_rejected(self):
        def edit(rows):
            rows[1]["ingredient"] = rows[0]["ingredient"]
            return rows
        with self.assertRaisesRegex(ValueError, "duplicate ingredient name"):
            validate_csv(write_variant(edit))

    def test_poultry_role_accepted(self):
        def edit(rows):
            rows[1]["role"] = "poultry_meat"
            return rows
        self.assertEqual(len(validate_csv(write_variant(edit))), 6)


if __name__ == "__main__":
    unittest.main()
