"""Small rank-oracle reference. Direct scans replace shared set maxima."""
from itertools import combinations, permutations
from random import Random
from check_boundary import greedy


def scan(rank, frozen, seq):
    out = set()
    start = rank(frozen)
    for x in seq:
        if rank(frozen | out | {x}) > start + len(out):
            out.add(x)
    return out


def family(rank, basis, seq, t, rng):
    contractions = [basis - set(j) for j in combinations(basis, min(len(basis), t))]
    key = seq.index

    def solve(labels):
        if not labels:
            return [set() for _ in contractions]
        sample = {x for x in labels if rng.randrange(2)}
        bases = solve(sample)
        kept = set()
        for x in labels:
            support = set()
            for c, f in zip(contractions, bases):
                if x in f or rank(c | f | {x}) > rank(c | f):
                    kept.add(x)
                    break
                support.update(y for y in f if rank(c | (f-{y}) | {x}) == rank(c | f))
            else:
                if support and key(max(support, key=key)) > key(x):
                    kept.add(x)
        assert kept & sample == set().union(*bases)
        sorted_kept = sorted(kept, key=key)
        ans = [scan(rank, c, sorted_kept) for c in contractions]
        assert ans == [scan(rank, c, sorted(labels, key=key)) for c in contractions]
        return ans

    return set().union(*solve(set(seq)))


def check(rank, order, basis, t, rng):
    outside = set(order) - basis
    dual = lambda s: len(s) + rank(set(order)-s) - len(basis)
    u = family(rank, basis, [x for x in order if x in outside], t, rng)
    v = family(dual, outside, [x for x in reversed(order) if x in basis], t, rng)
    fixed = basis-v
    result = fixed | scan(rank, fixed, [x for x in order if x in u | v])
    assert rank(result) == len(result) == len(basis)
    p = set()
    for x in order:
        p.add(x)
        d = rank(p)-len(basis & p)
        assert rank(p)-len(result & p) <= max(0, d-t)


def vamos(x):
    if len(x) != 4:
        return min(4, len(x))
    legs = {i//2 for i in x}
    return 3 if len(legs) == 2 and legs != {2, 3} else 4


if __name__ == '__main__':
    rng = Random(36)
    for mask in range(64):
        cols = [1, 2, 4, mask & 7, mask >> 3]
        table = {frozenset(s): len(greedy(cols, (), s))
                 for i in range(6) for s in combinations(range(5), i)}
        for order in permutations(range(5)):
            for t in (1, 2):
                check(lambda a: table[frozenset(a)], order, {0, 1, 2}, t, rng)
    print('15360 ordered binary batches passed')
    for _ in range(1000):
        b = scan(vamos, set(), rng.sample(range(8), 8))
        check(vamos, rng.sample(range(8), 8), b, rng.randrange(1, 5), rng)
    print('1000 Vamos batches passed')
