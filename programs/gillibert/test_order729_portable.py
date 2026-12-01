import gzip
import json
from pathlib import Path
import unittest

import order729_completeness
import order729_independent_check
import order729_periodic_search
import order729_portable_check

BUNDLE = Path(__file__).with_name("order729_portable.jsonl.gz")
SAMPLE = {5: 3, 72: 4, 95: 5, 307: 3}  # record id: nilpotency class
ADDED = {41, 88}  # open at G28, recorded at G29


def read_bundle():
    ids, lines = [], {}
    with gzip.open(BUNDLE, "rt") as stream:
        for line in stream:
            gid = int(line[6:line.index(",")])
            ids.append(gid)
            if gid in SAMPLE:
                lines[gid] = line
    return ids, lines


def periodic_profiles(record):
    for row in record["rows"]:
        for profile in row.get("profiles", ()):
            if order729_periodic_search.period(profile["word"]) is not None:
                yield row, profile


def spoil_word(line):
    """Change one letter in the middle of the first periodic sweep word."""
    record = json.loads(line)
    _, profile = next(periodic_profiles(record))
    word = profile["word"]
    middle = len(word) // 2
    profile["word"] = word[:middle] + ("1" if word[middle] != "1" else "0") + word[middle + 1:]
    return json.dumps(record)


def drop_sweep_row(line):
    record = json.loads(line)
    record["rows"].remove(next(row for row in record["rows"] if row["rule"] == "sweeps"))
    return json.dumps(record)


class Order729PortableTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ids, cls.lines = read_bundle()

    def test_bundle_has_360_records(self):
        self.assertEqual(len(self.ids), 360)
        self.assertEqual(len(set(self.ids)), 360)
        self.assertLessEqual(ADDED, set(self.ids))
        self.assertEqual(set(self.lines), set(SAMPLE))

    def test_portable_checker_accepts_sample(self):
        for gid, line in self.lines.items():
            got, counts, error = order729_portable_check.check_group(line)
            self.assertEqual((got, error), (gid, None))
            self.assertEqual(counts[f"class{SAMPLE[gid]}"], 1)
            self.assertGreater(counts["words"], 0)

    def test_independent_checker_accepts_sample(self):
        for gid, line in self.lines.items():
            got, ok, info, _ = order729_independent_check.check_record(line)
            self.assertEqual((got, ok, info["cls"]), (gid, True, SAMPLE[gid]))

    def test_periodic_word_is_found_again(self):
        record = json.loads(self.lines[72])
        (row, profile), = periodic_profiles(record)
        table = order729_portable_check.build_table(record["gens"])
        inv = [line.index(0) for line in table]
        search = order729_periodic_search.Row(table, inv, row["H"], row["c"])
        self.assertEqual(search.search(profile["ends"], 20000), (9, 2, profile["word"]))
        self.assertEqual(profile["word"], (profile["word"][:9] * 9)[:80])

    def test_both_checkers_reject_spoiled_word(self):
        line = spoil_word(self.lines[95])
        _, counts, error = order729_portable_check.check_group(line)
        self.assertIsNone(counts)
        self.assertIn("repeated left coset", error)
        _, ok, reason, _ = order729_independent_check.check_record(line)
        self.assertFalse(ok)
        self.assertEqual(reason, "repeated coset")

    def test_only_completeness_sees_a_deleted_row(self):
        line = drop_sweep_row(self.lines[95])
        self.assertIsNone(order729_portable_check.check_group(line)[2])
        self.assertTrue(order729_independent_check.check_record(line)[1])
        whole = order729_completeness.analyse((self.lines[95], 10, 12345))
        cut = order729_completeness.analyse((line, 10, 12345))
        self.assertEqual((whole["classes"], whole["classes_without_row"], whole["bad_rows"]), (8, 0, 0))
        self.assertEqual((cut["classes"], cut["classes_without_row"], cut["bad_rows"]), (8, 1, 0))


if __name__ == "__main__":
    unittest.main()
