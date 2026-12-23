"""Run python3 -B shy/test_sync_heap.py from the repository root."""
import heapq
from itertools import product
from random import Random
import unittest

if __package__:
    from .sync_heap import SyncHeap
else:
    from sync_heap import SyncHeap


class Item:
    comparisons = 0

    def __init__(self, priority, index):
        self.priority = priority
        self.index = index

    def __lt__(self, other):
        Item.comparisons += 1
        return self.priority < other.priority

    def __eq__(self, other):
        raise AssertionError("keys must be compared only with <")


class TestSync(unittest.TestCase):
    def check(self, trace):
        h = SyncHeap()
        exact = []
        pending = []
        for i, op in enumerate(trace):
            before = Item.comparisons
            if op == "find":
                self.assertIs(h.find_min(), exact[0][2] if exact else None)
            elif op == "reveal":
                self.assertCountEqual(map(id, h.reveal_deletions()), map(id, pending))
                pending = []
            elif op == "pop":
                self.assertIsNone(h.delete_min())
                if exact:
                    pending.append(heapq.heappop(exact)[2])
                self.assertEqual(Item.comparisons, before)
            else:
                x = Item(op, i)
                h.insert(x)
                heapq.heappush(exact, (op, i, x))
                self.assertEqual(Item.comparisons, before)
            self.assertEqual(len(h), len(exact))
        self.assertCountEqual(map(id, h.reveal_deletions()), map(id, pending))
        self.assertEqual(h.reveal_deletions(), [])
        while exact:
            self.assertIs(h.find_min(), heapq.heappop(exact)[2])
            h.delete_min()
        self.assertIsNone(h.find_min())

    def test_small(self):
        for ops in product([0, 1, "pop", "find", "reveal"], repeat=6):
            self.check(ops)

    def test_reports_and_ties(self):
        self.check([2, 1, 1, 1, "find", "pop", "find", 1, "pop", 1, "pop",
                    "find", "find", "reveal", "reveal", "pop", 2, "pop",
                    "pop", "pop", "find", 2, "pop", "find", "reveal"])
        self.check([0] * 400 + ["find"] + [0, "pop"] * 900 +
                   ["find", "reveal"] + ["pop"] * 500 + ["reveal"])

    def test_mixed_epochs(self):
        rng = Random(2311)
        for p in [0.2, 0.5, 0.8]:
            ops = []
            for _ in range(80):
                for _ in range(rng.randrange(1, 350)):
                    ops.append("pop" if rng.random() < p else rng.randrange(40))
                ops.append(rng.choice(["reveal", "find"]))
            self.check(ops)

    def test_every_batch_size(self):
        rng = Random(417)
        for n in [1, 2, 3, 7, 8, 9, 15, 16, 17, 63, 64, 65]:
            for b in range(n+1):
                values = [rng.randrange(15) for _ in range(n)]
                self.check(values + ["find"] + ["pop"] * b + ["reveal"])

    def test_latency_and_repeated_observations(self):
        h = SyncHeap()
        Item.comparisons = 0
        n = 16384
        for i in range(n):
            h.insert(Item(i, i))
        self.assertEqual(Item.comparisons, 0)
        self.assertEqual(h.find_min().index, 0)
        # This observation paid for the buffered insertions.
        self.assertGreaterEqual(Item.comparisons, n-1)
        before = Item.comparisons
        h.delete_min()
        self.assertEqual(Item.comparisons, before)
        self.assertEqual(h.find_min().index, 1)
        # A single deletion should not rescan the old population.
        self.assertLess(Item.comparisons - before, 100)
        before = Item.comparisons
        for _ in range(100):
            self.assertEqual(h.find_min().index, 1)
        self.assertEqual([x.index for x in h.reveal_deletions()], [0])
        self.assertEqual(h.reveal_deletions(), [])
        self.assertEqual(Item.comparisons, before)
        for _ in range(n//2):
            h.delete_min()
        self.assertEqual(Item.comparisons, before)
        self.assertEqual(h.find_min().index, n//2+1)
        removed = h.reveal_deletions()
        self.assertCountEqual([x.index for x in removed], range(1, n//2+1))


if __name__ == "__main__":
    unittest.main()
