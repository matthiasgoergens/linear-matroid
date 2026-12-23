"""Run with python3 -B gabow/test_check.py from the project root."""
import unittest
from pathlib import Path
from itertools import product

from check import independent, pair_oracle, read_matrix, run, solve, verify


class GabowTests(unittest.TestCase):
    def test_larson(self):
        cols = read_matrix(Path(__file__).with_name("larson.txt"))
        self.assertEqual(run(cols), {
            "pairs_checked": 2784, "by_adjacent_pairs_split": {3: 864, 7: 1728, 9: 192}
        })

    def test_all_rank_three(self):
        count = 0
        for right in product(range(8), repeat=3):
            if independent(right, 7):
                count += 1
                self.assertIn("path", run((1, 2, 4) + right, 7))
        self.assertEqual(count, 168)

    def test_closed_cut(self):
        # Artificial legal states on six items, NOT claimed to be a matroid.
        # Start 012 leads only to 123. Its complement 045 is unreachable.
        states = {7, 14, 49, 56}
        legal = states.__contains__
        self.assertEqual(solve(63, 7, legal), {"cut": [7, 14]})
        self.assertTrue(verify(63, 7, legal, {"cut": [7, 14]}))
        for bad in ([], [7], [14], [7, 14, 56], [7, 14, 15]):
            self.assertFalse(verify(63, 7, legal, {"cut": bad}))

    def test_nonextendible_exchange(self):
        legal = pair_oracle((1, 2, 4, 3, 5, 7))
        self.assertTrue(legal(38))
        self.assertFalse(any(legal(38 ^ a ^ b) for a in (2, 4) for b in (8, 16)))
        self.assertTrue(verify(63, 7, legal, {"path": [7, 14, 28, 56]}))

    def test_bad_path(self):
        legal = pair_oracle((1, 2, 4, 1, 2, 4))
        for path in ([7, 56], [7, 14, 14, 56], [7, 13, 28, 56]):
            self.assertFalse(verify(63, 7, legal, {"path": path}))


if __name__ == "__main__":
    unittest.main()
