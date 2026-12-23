"""Run python3 -B shy/test_sparse.py at the repository root."""
from itertools import permutations, product
from random import Random
import unittest

from shy import _Key
from sparse import _compress_sparse, _select, survivors
from test_shy import exact


class TestSparse(unittest.TestCase):
    def test_hidden_pair(self):
        def trace(pair):
            log = []

            class Item:
                def __init__(self, i, v):
                    self.i, self.v = i, v

                def __lt__(self, other):
                    log.append((self.i, other.i, self.v < other.v))
                    return self.v < other.v

            values = list(range(512, 2, -1)) + pair
            flags = [False]*15 + [True]*496 + [False]
            keys = [_Key(Item(i, x), i) for i, x in enumerate(values)]
            data = _compress_sparse(keys, flags)
            return log, data, exact(values, flags)
        x, y = trace([1, 2]), trace([2, 1])
        self.assertEqual(x[:2], y[:2])
        self.assertNotEqual(x[2], y[2])
        self.assertFalse(any({i, j} == {510, 511} for i, j, _ in x[0]))

    def test_ranks(self):
        for vs in permutations(range(5)):
            keys = [_Key(x, i) for i, x in enumerate(vs)]
            for flags in product((0, 1), repeat=5):
                keep = exact(vs, flags)
                answer = {}
                for side in (False, True):
                    order = sorted((i for i, b in enumerate(keep) if b == side),
                                   key=vs.__getitem__)
                    for rank, i in enumerate(order, 1):
                        answer[side, rank] = i
                self.assertEqual(_select(keys, flags, list(answer)), answer)

    def test_certificates(self):
        rng = Random(731)
        for _ in range(300):
            n = rng.randrange(1, 650)
            values = [rng.randrange(12) for _ in range(n)]
            flags = [rng.randrange(2) for _ in values]
            keys = [_Key(x, i) for i, x in enumerate(values)]
            reps, bits, groups = _compress_sparse(keys, flags, rng.randrange(15, 130))
            chosen = exact([(values[i], i) for i in reps], bits)
            truth = exact(values, flags)
            lifted = [i for g, take in zip(groups, chosen) if take for i in g]
            self.assertEqual(len(set(lifted)), len(lifted))
            self.assertTrue(all(truth[i] for i in lifted))

    def test_recursive(self):
        rng = Random(418)
        for n in (511, 512, 513, 1024, 1025, 4097):
            for p in (0, .25, .5, .75, 1):
                bits = [rng.random() < p for _ in range(n)]
                for values in (range(n), [5]*n, [rng.randrange(55) for _ in range(n)]):
                    self.assertEqual(survivors(values, bits), exact(values, bits))


if __name__ == '__main__':
    unittest.main()
