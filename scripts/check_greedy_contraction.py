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
    saved = gap = drops = 0
    for c, p in dist.items():
        extra = 0
        for x in bits(c):
            plus = ans[c ^ x] & ~ans[c]
            assert plus.bit_count() == f[c] - f[c ^ x]
            drops += p * plus.bit_count()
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
    if len({f[c] for c in dist}) == 1:
        assert gap**2 <= 2 * drops * saved * total**2
        stats['fixed_rank'] += 1
    stats['selectors'] += 1
    if not all(f[c] == k for c in dist):
        return
    # Measure the least worst overload, in units of 1/24.
    x = [sum(p * (c & s).bit_count() for c, p in dist.items()) for s in range(16)]
    h = [u for u in range(16) if not u & ~ans[0] and u.bit_count() == f[-1]-k]
    defect = min(max(x[s]+total*((u & s).bit_count()-f[s]) for s in range(16)) for u in h)
    rank_gain = [sum(p*(f[c | u]-k) for c, p in dist.items()) for u in range(len(f))]
    for u, gain in enumerate(rank_gain):
        captured = sum(p*(ans[c] & u).bit_count() for c, p in dist.items())
        assert captured <= gain
        first = sorted(w, key=lambda y: not y & u)
        assert sum(p*(greedy(f, first, c) & u).bit_count() for c, p in dist.items()) == gain
    residual = f[-1]-k
    rho = total*residual - max(rank_gain[u] for u in h)
    worst = total*residual - max(rank_gain[u] for u in range(len(f)) if u.bit_count() == residual)
    assert 0 <= worst <= rho and defect <= rho and rho*total <= gap
    stats['strict'] += int(defect < rho)
    stats['zero_to_positive'] += int(defect == 0 < rho)
    stats['independent'] += 1
    stats['positive'] += int(defect > 0)


def separation():
    # Two direct summands U(2,3). In each, the last label is the pair sum.
    f = [min(2, (u & 19).bit_count()) + min(2, (u & 44).bit_count()) for u in range(64)]
    law = [c for c in range(16) if c.bit_count() == 2]
    assert max((s & 15).bit_count() + 2*(s & 48).bit_count()-2*f[s] for s in range(64)) == 0
    assert min(sum(4-f[c | u] for c in law) for u in range(64) if u.bit_count() == 2) == 2
    for order in permutations(bits(63)):
        a = [greedy(f, order, c) for c in law]
        gap = sum((u & ~v).bit_count() for u in a for v in a)
        assert gap >= 12
        mu = [sum(bool(x & u) for u in a) for x in bits(63)]
        for h in range(64):
            captures = sum((u & h).bit_count() for u in a)
            assert captures <= sum(f[c | h]-2 for c in law)
        for price in range(7):
            assert sum(max(m-price, 0) for m in mu) <= max(
                sum(f[c | h]-2 for c in law)-price*h.bit_count() for h in range(64))


if __name__ == '__main__':
    fs = list(matroids(4))
    stats = Counter()
    for aux in fs:
        law = Counter(greedy(aux, o) for o in permutations(bits(15)))
        for f in fs:
            check(f, law, stats)
    print(stats)
    separation()
