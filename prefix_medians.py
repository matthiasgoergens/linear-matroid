"""Lazy rank queries with frozen pivots. See PREFIX_MEDIANS.md."""
from random import Random


class Buffer:
    def __init__(self):
        self.pending = []
        self.pivot = None
        self.size = 0

    def add(self, item):
        self.pending.append(item)
        self.size += 1


class LazyRanks:
    """Append a unique label, then select any zero-based rank."""
    def __init__(self, less, rng=None):
        self.root = Buffer()
        self.less = less
        self.rng = rng
        self.comparisons = self.visits = 0

    def append(self, label):
        i = self.root.size
        priority = self.rng.getrandbits(64) if self.rng is not None else i
        self.root.add((priority, i, label))

    def select(self, rank):
        u = self.root
        if not 0 <= rank < u.size:
            raise IndexError(rank)
        while True:
            self.visits += 1
            if u.pivot is None:
                # Resolve priority only when a node first needs a pivot.
                u.pivot = min(u.pending) if self.rng is not None else u.pending[0]
                u.left, u.right = Buffer(), Buffer()
            for item in u.pending:
                if item is u.pivot:
                    continue
                self.comparisons += 1
                side = u.left if self.less(item[2], u.pivot[2]) else u.right
                side.add(item)
            u.pending.clear()
            if rank == u.left.size:
                return u.pivot[2]
            if rank < u.left.size:
                u = u.left
            else:
                rank -= u.left.size + 1
                u = u.right


def check():
    from itertools import permutations
    from bisect import insort
    rng = Random(523)

    def run(order, priorities):
        buf = LazyRanks(int.__lt__, priorities)
        seen = []
        for i, x in enumerate(order):
            buf.append(x)
            insort(seen, x)
            assert buf.select(i//2) == seen[i//2]
        return buf.comparisons, buf.visits

    for n in range(1, 9):
        # A fixed priority vector and FIFO have the same distribution.
        priorities = Random(3201).getstate()
        from collections import Counter
        a, b = Counter(), Counter()
        for order in permutations(range(n)):
            a[run(order, None)] += 1
            rng.setstate(priorities)
            b[run(order, rng)] += 1
        assert a == b
    print('n, FIFO comparisons/item, priority comparisons/item, priority visits/item')
    for n in (256, 1024, 4096, 16384):
        counts = [0, 0, 0]
        for _ in range(20):
            order = rng.sample(range(n), n)
            counts[0] += run(order, None)[0]
            c, v = run(order, rng)
            counts[1] += c
            counts[2] += v
        print(n, *(round(x/(20*n), 3) for x in counts))


if __name__ == '__main__':
    check()
