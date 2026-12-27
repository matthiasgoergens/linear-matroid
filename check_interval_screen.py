"""Exercise interval screening on binary matroids with hidden wide intervals."""
from itertools import combinations, permutations
from random import Random

rng = Random(1708)


def greedy(cols, order):
    span = {0}
    basis = set()
    for i in order:
        if cols[i] not in span:
            basis.add(i)
            span |= {v ^ cols[i] for v in span}
    return basis


def subsets(seq, size):
    for s in combinations(sorted(seq), size):
        yield set(s)


def test():
    n = 7
    labels = set(range(n))
    cols = [rng.randrange(16) for _ in labels]
    t = rng.randrange(1, 4)
    lo = [rng.randrange(max(0, i-t), i+1) for i in range(n)]
    hi = [rng.randrange(i, min(n, lo[i]+t+1)) for i in range(n)]
    for i in rng.sample(range(n), 2):
        lo[i], hi[i] = 0, n-1
    wide = {i for i in labels if hi[i]-lo[i] > t}
    opt = greedy(cols, range(n))
    basis = greedy(cols, sorted(range(n), key=lambda i: (lo[i], i)))
    edges = {(b, x) for b in basis for x in labels-basis
             if len(greedy(cols, (basis-{b}) | {x})) == len(basis)}
    assert all(lo[b] <= lo[x] for b, x in edges)
    lists = {a: sorted({lo[x] for b, x in edges if lo[b] == a})[:t+2]
             for a in set(lo)}
    flags = {b for b in basis if len(lists[lo[b]]) == t+2
             and lists[lo[b]][-1] <= hi[b]}
    seen = {(b, x) for b, x in edges if lo[x] in lists[lo[b]][:t+1]
            and lo[x] <= hi[b]}
    assert flags <= wide
    assert all(b in flags or x >= b or (b, x) in seen for b, x in edges)
    assert all(-2*t <= b-x <= t for b, x in seen if not {b, x} & wide)
    alternate = False
    for k in range(len(flags), len(wide)+1):
        found = False
        for extra in subsets(labels-flags, k-len(flags)):
            drop = flags | extra
            left = labels-drop
            graph = [(b, x) for b, x in seen if b in left and x in left]
            for order in permutations(sorted(left)):
                f = dict(zip(order, range(len(order))))
                if all(-2*t <= f[b]-f[x] <= t for b, x in graph):
                    assert all(f[b]-f[x] in range(-2*t, t+1) for b, x in edges
                               if x < b and b in left and x in left)
                    pred = greedy(cols, sorted(drop & basis) + sorted(left))
                    assert len(pred) == len(opt) and len(opt-pred) <= k
                    found = True
                    alternate |= bool(drop-wide)
                    break
        if found:
            return bool(flags), alternate
    raise AssertionError("no feasible deletion")


if __name__ == '__main__':
    results = [test() for _ in range(3000)]
    print(len(results), 'cases, flags and alternative minimum deletions:',
          *map(sum, zip(*results)))
