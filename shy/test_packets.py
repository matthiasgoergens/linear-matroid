"""Compare packet certificates and recursive answers with ordinary heapq."""
from random import Random
import unittest
from packets import compress, survivors
from shy import _Key
from test_shy import exact, reference


class TestPackets(unittest.TestCase):
    def check_bins(self, sizes, pops, values):
        keys = [_Key(x, i) for i, x in enumerate(values)]
        batches, raw, start = [], [], 0
        for size, k in zip(sizes, pops):
            batches.append((list(range(start, start+size)), k))
            raw.extend(values[start:start+size])
            raw.extend([None]*k)
            start += size
        truth = reference(raw)
        groups, bits = compress(keys, batches)
        self.assertGreaterEqual(sum(bits), len(groups)-sum(pops)//12)
        chosen = exact([(values[w[0]], w[0]) for w in groups], bits)
        for take, w in zip(chosen, groups):
            if take:
                self.assertEqual(len(w), 5)
                self.assertTrue(all(truth[i] for i in w))
        return bits

    def test_carry(self):
        # Only one cheap key left after 11 pops. Next bin has no packet.
        self.assertEqual(self.check_bins([16, 1], [11, 1], list(range(17))), [False])
        # Unsuccessful compressed deletes cannot cancel future insertions.
        self.assertEqual(self.check_bins([15, 16], [12, 0], list(range(31))), [True])
        self.assertEqual(self.check_bins([16, 2], [10, 1], [0]*18), [True])

    def test_bins(self):
        rng = Random(102)
        for _ in range(3000):
            sizes = [rng.randrange(100) for _ in range(rng.randrange(1, 14))]
            pops = [rng.randrange(s+1) for s in sizes]
            self.check_bins(sizes, pops, [rng.randrange(25) for _ in range(sum(sizes))])

    def test_recursive(self):
        rng = Random(103)
        for n in [511, 512, 513, 1025, 4097, 20000]:
            for p in [0, .15, .49, .5, .51, .9, 1]:
                bits = [rng.random() < p for _ in range(n)]
                for vals in [range(n), range(n, 0, -1), [1]*n,
                             [rng.randrange(100) for _ in range(n)]]:
                    self.assertEqual(survivors(vals, bits), exact(vals, bits))


if __name__ == '__main__':
    unittest.main()
