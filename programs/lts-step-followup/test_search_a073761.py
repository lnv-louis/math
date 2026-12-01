"""Check the restricted census against full, one-digit long division."""

from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


class TestTwoInCertificate(unittest.TestCase):
    def test_against_full_periods(self):
        limit = 20_000
        expected = []
        for p in range(11, limit, 10):
            if any(p % k == 0 for k in range(2, isqrt(p) + 1)):
                continue
            r, d, two_in = 1, 0, False
            counts = [0] * 10
            while True:
                two_in |= r == 2
                digit, r = divmod(10 * r, p)
                counts[digit] += 1
                d += 1
                if r == 1:
                    break
            if d % 10 or 3 * d > p - 1 or not two_in:
                continue
            first = sum(counts[i] for i in (0, 4, 5, 9)) // 2
            second = sum(counts[i] for i in (1, 3, 6, 8)) // 2
            expected.append((p, d, first, second))

        self.assertTrue(expected)
        source = Path(__file__).with_name("search_a073761.c")
        with TemporaryDirectory() as directory:
            binary = str(Path(directory) / "search_a073761")
            subprocess.run(
                ["cc", "-std=c11", "-O2", "-fopenmp", "-Wall", "-Wextra", "-Werror",
                 str(source), "-lm", "-o", binary],
                check=True,
            )
            run = subprocess.run(
                [binary, "2", str(limit), "3", str(limit), "two-in-certificate"],
                capture_output=True,
                text=True,
                check=True,
            )
        actual = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
        self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
