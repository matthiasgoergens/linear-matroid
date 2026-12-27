"""Check the sample transfer for arbitrary forbidden extrema, in true order."""
from itertools import combinations
from random import Random


def subsets(s):
    for i in range(len(s)+1):
        for a in combinations(sorted(s), i):
            yield frozenset(a)


def check(n, k, rng, block):
    universe = frozenset(range(n))
    # A rule naming x means we may settle x if it comes first (or last).
    rules = {x: [] for x in universe}
    for t in combinations(sorted(universe), k+1):
        x = rng.choice(t)
        rules[x].append((frozenset(t) - {x}, rng.choice([min, max])))

    def closure(seed, u):
        return seed | {x for x in u if any(t <= seed for t, _ in rules[x])}

    parts = [frozenset(range(i, min(n, i+block))) for i in range(0, n, block)]
    m = k+1
    seed_sets = [[closure(r, u) for r in subsets(u) if len(r) <= m] for u in parts]
    thresholds = {}
    for s in subsets(universe):
        thresholds[s] = {}
        for x in universe - s:
            lower = max((min(t) for t, f in rules[x] if f is min and t <= s), default=None)
            upper = min((max(t) for t, f in rules[x] if f is max and t <= s), default=None)
            thresholds[s][x] = lower, upper
    missed = cases = 0
    for a in subsets(universe):
        outside = universe - a
        missed += sum(len(u - closure(a & u, u)) for u in parts)
        penalty = sum(max([0]+[len(f & a)-len(f & outside) for f in seeds])
                      for seeds in seed_sets)
        for s in subsets(a):
            cases += 1
            covered = set()
            for u, seeds in zip(parts, seed_sets):
                d = s & u
                assert min(len(d - closure(r, u)) for r in subsets(d)
                           if len(r) <= m)*(m+1) <= k*len(u)
                covered.update(closure(d, u) & outside)
            assert (len(s)-len(covered)-penalty)*(m+1) <= k*n
            settled = set()
            gaps = {}
            for x in outside:
                lo, hi = thresholds[s][x]
                if (lo is not None and lo > x) or (hi is not None and hi < x):
                    settled.add(x)
                    continue
                slot = sum(y < x for y in s)
                if any(abs(slot-sum(y < z for y in s)) <= block
                       for z in (lo, hi) if z is not None):
                    gaps.setdefault(slot, set()).add(x)
                else:
                    assert x not in covered
            for g in gaps.values():
                assert len(g & covered) <= 2*block
            assert len(settled)+sum(min(2*block, len(g)) for g in gaps.values()) >= len(covered)
    assert missed <= (1 << n)*len(parts)*k
    return cases


if __name__ == '__main__':
    rng = Random(3842)
    total = sum(check(n, k, rng, b) for n in range(4, 9) for k in (1, 2, 3)
                for b in (2, 4, n))
    print(total, 'sample/subsample pairs checked')
