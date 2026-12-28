"""Run python3 -B scripts/test_meld_sync.py from the repository root."""
import heapq
from itertools import product
from random import Random
import unittest

from meld_sync import MeldSyncHeap


class Item:
    """Object identity distinguishes equal priorities, including across melds."""

    def __init__(self, priority):
        self.priority = priority

    def __lt__(self, other):
        return self.priority < other.priority


class TestMeldSync(unittest.TestCase):
    def check(self, n, trace):
        heaps = [MeldSyncHeap() for _ in range(n)]
        live = [[] for _ in heaps]
        pending = [[] for _ in heaps]

        def find(i):
            self.assertIs(heaps[i].find_min(), live[i][0][2] if live[i] else None)

        def reveal(i):
            actual = heaps[i].reveal_deletions()
            self.assertIsInstance(actual, list)
            self.assertCountEqual(map(id, actual), map(id, pending[i]))
            pending[i].clear()

        def pop(i):
            self.assertIsNone(heaps[i].delete_min())
            if live[i]:
                pending[i].append(heapq.heappop(live[i])[2])

        for time, (i, op) in enumerate(trace):
            if op == "find":
                find(i)
            elif op == "reveal":
                reveal(i)
            elif op == "pop":
                pop(i)
            elif isinstance(op, tuple):
                _, j = op
                heaps[i].meld(heaps[j])
                live[i].extend(live[j])
                heapq.heapify(live[i])
                live[j].clear()
                pending[i].extend(pending[j])
                pending[j].clear()
                self.assertEqual(len(heaps[j]), 0)
            else:
                item = Item(op)
                heaps[i].insert(item)
                heapq.heappush(live[i], (op, time, item))
            self.assertEqual(len(heaps[i]), len(live[i]))

        # Check every donor too. A find leaves its pending report intact.
        for i in range(n):
            find(i)
            reveal(i)
            reveal(i)
            while live[i]:
                find(i)
                pop(i)
                self.assertEqual(len(heaps[i]), len(live[i]))
            pop(i)
            find(i)
            reveal(i)
            reveal(i)

    def test_small(self):
        events = [(i, op) for i in range(2)
                  for op in (0, 1, "pop", "find", "reveal", ("meld", 1-i))]
        for trace in product(events, repeat=4):
            self.check(2, trace)

    def test_global_ties_and_reuse(self):
        self.check(3, [
            (1, 4), (0, 4), (1, 4), (0, 4), (1, "find"), (0, "find"),
            (0, ("meld", 1)), (0, "find"), (0, "pop"), (0, "find"),
            (1, "reveal"), (1, 4), (1, "find"), (1, ("meld", 0)),
            (0, "find"), (0, "reveal"), (1, "find"), (1, "reveal"),
            (0, 1), (0, "pop"), (2, 0), (2, "pop"), (2, "find"),
            (0, ("meld", 2)), (1, ("meld", 0)), (0, "reveal"), (1, "reveal"),
        ])

    def test_observed_and_fresh_subtrees(self):
        # Both observed children have unrevealed reports and silent work.
        # The other two children are first observed after joining this pair.
        ops = []
        for i in range(4):
            ops.extend((i, (j * 5 + i) % 13) for j in range(65 + i))
            ops.extend([(i, "pop")] * (7 + i))
            if i < 2:
                ops.append((i, "find"))
            ops.extend([(i, -1), (i, 9), (i, "pop"), (i, "pop")])
        ops.extend([(0, ("meld", 1)), (2, ("meld", 3)), (2, "pop"),
                    (2, ("meld", 0)), (2, "pop"), (2, "find"), (2, "find"),
                    (2, "reveal"), (2, "reveal")])
        self.check(4, ops)

    def test_random(self):
        rng = Random(48213)
        for observed in (0, 0.03, 0.25):
            for trial in range(40):
                n = rng.randrange(2, 9)
                ops = []
                for _ in range(250):
                    i = rng.randrange(n)
                    if rng.random() < observed:
                        op = rng.choice(("find", "reveal"))
                    elif rng.random() < 0.18:
                        op = ("meld", (i + rng.randrange(1, n)) % n)
                    elif rng.random() < 0.43:
                        op = "pop"
                    else:
                        op = rng.randrange(-3, 4)
                    ops.append((i, op))
                with self.subTest(observed=observed, trial=trial):
                    self.check(n, ops)


if __name__ == "__main__":
    unittest.main()
