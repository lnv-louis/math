import json
from pathlib import Path
import unittest

from check_gp import check, p1_is_path
from search_gp import cycle_count, parameters, search


class GPTest(unittest.TestCase):
    def test_parameters(self):
        self.assertEqual(list(parameters(29, 42)), [(29, 12), (34, 13), (37, 6), (41, 9)])

    def test_search_and_check(self):
        squares = search(37, 6)
        self.assertEqual(cycle_count(37, 6, squares), 1)
        self.assertEqual(check({"m": 37, "k": 6, "squares": squares}), 28)
        self.assertTrue(p1_is_path(37, 6))

    def test_rejects_short_certificate(self):
        record = json.loads(Path("gp_certificates.jsonl").read_text().splitlines()[0])
        record["squares"] = record["squares"][1:]
        with self.assertRaises(ValueError):
            check(record)


if __name__ == "__main__":
    unittest.main()
