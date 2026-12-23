"""Independent exact reference and certificate tests. Run python3 -B shy/test_shy.py."""
import heapq
from itertools import permutations, product
from random import Random
import unittest

from shy import _Key, _compress, _contract, _lift, evaluate, survivors


def reference(ops):
    heap = []
    keep = []
    for x in ops:
        if x is None:
            if heap:
                keep[heapq.heappop(heap)[1]] = False
        else:
            heapq.heappush(heap, (x, len(keep)))
            keep.append(True)
    return keep


def exact(values, grows):
    return reference(x for v, g in zip(values, grows)
                     for x in ((v,) if g else (v, None)))


class TestShy(unittest.TestCase):
    def check_pass(self, values, grows, width):
        keys = [_Key(x, i) for i, x in enumerate(values)]
        reps, bits, groups = _compress(keys, grows, width)
        # Use the true total order for the compressed reference, even after
        # reordering tied occurrences inside a block.
        chosen = exact([(values[i], i) for i in reps], bits)
        cert = _lift(len(keys), reps, chosen, groups)
        truth = exact(values, grows)
        self.assertTrue(all(not a or b for a, b in zip(cert, truth)))
        blocks = (len(keys) + width - 1) // width
        self.assertGreaterEqual(sum(cert), sum(grows) - 9 * blocks)
        self.assertLessEqual(4 * len(reps), len(keys) + 3 * blocks)
        residual = [v for v, fixed in zip(values, cert) if not fixed]
        self.assertEqual(exact(residual, _contract(grows, cert)),
                         [v for v, fixed in zip(truth, cert) if not fixed])

    def test_worked_example(self):
        values = [0, -1, *range(1, 9), 10, 12, 14, 16, 18, 20, 21, 22, 23, 24]
        grows = [0, 0] + [1]*8 + [1, 0, 0, 1, 0, 0, 1, 0, 0, 1]
        keys = [_Key(x, i) for i, x in enumerate(values)]
        reps, bits, groups = _compress(keys, grows, 10)
        sample = [values[i] for i in reps]
        self.assertEqual(sample, [0, 8, 4, 20, 12, 24])
        self.assertEqual(bits, [0, 1, 1, 0, 0, 1])
        chosen = exact(sample, bits)
        self.assertEqual(chosen, [False]*3 + [True]*3)
        cert = _lift(len(keys), reps, chosen, groups)
        self.assertEqual([v for v, c in zip(values, cert) if c],
                         [12, 14, 16, 18, 20, 24])
        remaining = [v for v, c in zip(values, cert) if not c]
        ans = exact(remaining, _contract(grows, cert))
        self.assertEqual([v for v, a in zip(remaining, ans) if a],
                         [7, 8, 10, 21, 22, 23])
        self.check_pass(values, grows, 10)

    def test_all_six(self):
        for order in permutations(range(6)):
            for bits in product((0, 1), repeat=6):
                self.check_pass(order, bits, 5)

    def test_raw(self):
        for ops in product((0, 1, 2, None), repeat=8):
            self.assertEqual(evaluate(ops), reference(ops))

    def test_compression(self):
        rng = Random(312)
        for _ in range(3000):
            n = rng.randrange(1, 150)
            values = [rng.randrange(20) for _ in range(n)]
            p = rng.random()
            bits = [rng.random() < p for _ in range(n)]
            self.check_pass(values, bits, rng.randrange(4, 40))

    def test_recursive(self):
        rng = Random(241)
        for n in [255, 256, 257, 511, 512, 513, 1025, 8193, 50000]:
            for p in [0, 0.05, 0.49, 0.5, 0.51, 0.95, 1]:
                bits = [rng.random() < p for _ in range(n)]
                for values in [range(n), range(n, 0, -1), [4] * n,
                               [rng.randrange(100) for _ in range(n)]]:
                    self.assertEqual(survivors(values, bits), exact(values, bits))

    def test_raw_recursive(self):
        rng = Random(117)
        for p in [0.15, 0.33, 0.45, 0.50, 0.65]:
            ops = [None if rng.random() < p else rng.randrange(5000)
                   for _ in range(25000)]
            self.assertEqual(evaluate(ops), reference(ops))

    def test_comparisons(self):
        class Counted:
            count = 0

            def __init__(self, v):
                self.v = v

            def __lt__(self, other):
                Counted.count += 1
                return self.v < other.v

            def __eq__(self, other):
                raise AssertionError("only < may be used")

        rng = Random(1501)
        for n in [257, 4096, 65536]:
            values = [rng.randrange(10*n) for _ in range(n)]
            bits = [i % 2 == 0 for i in range(n)]
            Counted.count = 0
            result = survivors(list(map(Counted, values)), bits)
            self.assertEqual(result, exact(values, bits))
            print(f"n={n}, {Counted.count/n:.2f} comparisons per item")
            self.assertLess(Counted.count, 500*n)


if __name__ == "__main__":
    unittest.main()
