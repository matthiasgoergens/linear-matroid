"""Direct scans test the parallel rule. They do not implement fast set minima."""
from itertools import permutations
from random import Random
from check_boundary import greedy


def round_step(rank, ground, basis, key):
    groups = {}
    rejected = set()
    for b in basis:
        row = [b] + [x for x in ground - basis
                     if rank(basis - {b} | {x}) == len(basis)]
        x = min(row, key=key)
        groups.setdefault(x, []).append(b)
        rejected.update(y for y in row if y != b and key(b) > key(y))
    removed = {max(group, key=key) for group in groups.values()}
    return (basis - removed) | groups.keys(), set(groups), ground - basis - rejected


def check(cols, order, r):
    ground = set(order)
    basis = set(range(r))
    answer = greedy(cols, (), order)
    key = order.index
    def rank(a):
        return len(greedy(cols, (), a))

    def deficits(b):
        d = 0
        out = []
        for x in order:
            d += (x in answer) - (x in b)
            out.append(d)
        return out

    initial = deficits(basis)
    for _ in range(max(initial, default=0) + 1):
        before = deficits(basis)
        new, good, bad = round_step(rank, ground, basis, key)
        assert len(new) == rank(new) == r
        assert good <= answer and bad.isdisjoint(answer)
        assert len(ground - good - bad) <= 2*sum(d > 0 for d in before)
        assert all(0 <= y <= max(0, x-1) for x, y in zip(before, deficits(new)))
        if new == basis:
            assert new == answer
            return
        basis = new
    raise AssertionError('budget exceeded')


if __name__ == '__main__':
    for mask in range(512):
        cols = [1, 2, 4] + [(mask >> (3*i)) & 7 for i in range(3)]
        for seq in permutations(range(6)):
            check(cols, seq, 3)
    print('368640 small ordered binary cases passed')
    rng = Random(507)
    for _ in range(500):
        r = rng.randrange(1, 16)
        cols = [1 << i for i in range(r)] + [rng.getrandbits(r) for i in range(r)]
        check(cols, rng.sample(range(2*r), 2*r), r)
    print('500 larger binary cases passed')
