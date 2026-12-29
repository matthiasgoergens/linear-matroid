"""All four-label target/selector pairs. Auxiliary priorities are iid continuous."""
from itertools import permutations
from collections import Counter
from check_span_forecast import matroids, bits


def greedy(rank, order, c=0):
    chosen = 0
    for x in order:
        if rank[c | x] > rank[c]:
            chosen |= x
            c |= x
    return chosen


def check(f, dist, stats):
    # Fix the true order by relabelling both matroids.
    w = list(bits(15))
    ans = [greedy(f, w, c) for c in range(16)]
    total = sum(dist.values())
    assert total == 24
    saved = gap = 0
    for c, p in dist.items():
        extra = 0
        for x in bits(c):
            plus = ans[c ^ x] & ~ans[c]
            assert plus.bit_count() == f[c] - f[c ^ x]
            extra |= plus
        assert (extra | ans[c]) & ~ans[0] == 0
        saved += p * extra.bit_count()
        for d, q in dist.items():
            change = ans[d] & ~ans[c]
            if (c & ~d).bit_count() == 1:
                assert change & ~extra == 0
            gap += p * q * change.bit_count()
    k = next(iter(dist)).bit_count()
    assert gap**2 <= 2 * k * saved * total**3
    stats['selectors'] += 1
    if not all(f[c] == k for c in dist):
        return
    # Measure the least worst overload, in units of 1/24.
    x = [sum(p * (c & s).bit_count() for c, p in dist.items()) for s in range(16)]
    h = [u for u in range(16) if not u & ~ans[0] and u.bit_count() == f[-1]-k]
    defect = min(max(x[s]+total*((u & s).bit_count()-f[s]) for s in range(16)) for u in h)
    assert defect * total <= gap
    stats['independent'] += 1
    stats['positive'] += int(defect > 0)


if __name__ == '__main__':
    fs = list(matroids(4))
    stats = Counter()
    for aux in fs:
        law = Counter(greedy(aux, o) for o in permutations(bits(15)))
        for f in fs:
            check(f, law, stats)
    print(stats)
