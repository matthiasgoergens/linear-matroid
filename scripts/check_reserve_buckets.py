"""Exhaust all cut sets, outsider orders and single-transfer local optima."""
from collections import Counter
from itertools import permutations, product
from check_fractional_probes import check


def bitset(mask):
    return [1 << i for i in range(mask.bit_length()) if mask >> i & 1]


def test(m, low, rank, stats):
    if m != 3:
        return
    assert low == rank
    X, Y = 7, 56
    anchors = bitset(Y)
    orders = [p for p in permutations(bitset(63)) if [x for x in p if x & Y] == anchors]

    def solve(order, omit=0, force=0):
        s = force
        for x in order:
            if not x & omit and rank[s | x] > rank[s]:
                s |= x
        return s ^ force

    for cuts in range(4):
        ends = bitset(cuts << 3) + [32]
        pref = [0] + [(y*2-1) & Y for y in ends]
        def t(u, x):
            return next(i for i, p in enumerate(pref) if rank[u | p | x] == rank[u | p])

        def score(j):
            return sum(rank[j | p] + rank[(X ^ j) | p] for p in pref), -j.bit_count()

        # Search all minors for the minimum loss of aligned pairs.
        loss = 3
        for c in range(64):
            h = c.bit_count()
            if h >= loss or rank[c] < h:
                continue
            for remove in range(64):
                if c & remove or remove.bit_count() != h:
                    continue
                a, b = X & ~(c|remove), Y & ~(c|remove)
                if a.bit_count() != 3-h or rank[c | a] != 3 or rank[c | b] != 3:
                    continue
                if all(rank[c | (p & b)] == sum(rank[c | (p & b) | x] == rank[c | (p & b)]
                                               for x in bitset(a)) + h for p in pref):
                    loss = h
                    break
        def gap(slots):
            prefix = saved = 0
            for i, p in enumerate(pref[1:]):
                x = sum(1 << k for k in range(3) if slots[k] == i)
                saved += rank[prefix | x] + rank[prefix | p] - rank[prefix] - rank[prefix | x | p]
                prefix |= p | x
            return 3-saved
        delta = min(map(gap, product(range(len(ends)), repeat=3)))
        assert loss <= delta <= 2*loss
        stats['loss', loss, delta] += 1
        for j in range(8):
            if any(score(j ^ x) > score(j) for x in bitset(X)):
                continue
            stats['splits'] += 1
            r = X ^ j
            risk = j.bit_count()
            exams = {x: t(r, x) for x in bitset(j)}
            assert all(0 < i < t(j ^ x, x) for x, i in exams.items())
            home = {x: t(j, x) for x in bitset(r)}
            assert all(0 < i <= t(r ^ x, x) for x, i in home.items())
            excess = sum(max(0, list(home.values()).count(i) - (p ^ pref[i-1]).bit_count())
                         for i, p in enumerate(pref) if i)
            assert excess <= risk
            assert risk <= delta <= 2*risk
            # Build the aligned minor directly.
            c = j
            a = b = previous = 0
            for i, p in enumerate(pref[1:], 1):
                z = j | previous
                for x in home:
                    if home[x] == i and rank[z | x] > rank[z]:
                        a |= x
                        z |= x
                extra = 0
                for y in bitset(p ^ previous):
                    if rank[z | y] > rank[z]:
                        extra |= y
                        z |= y
                c |= extra
                z = j | previous | extra
                for y in bitset(p ^ previous):
                    if rank[z | y] > rank[z]:
                        b |= y
                        z |= y
                previous = p
            assert rank[c] == c.bit_count() <= 2*risk
            assert rank[c | a] == rank[c | b] == 3
            assert a.bit_count() == b.bit_count() == 3-rank[c]
            for i, p in enumerate(pref):
                z = c | (b & p)
                tx = c | sum(x for x in home if x & a and home[x] <= i)
                assert rank[tx] == rank[z] == rank[tx | z]
            for order in orders:
                # Use the last bucket for everything past the last internal cut.
                slot = {x: 1+sum(order.index(y)<order.index(x) for y in ends[:-1])
                        for x in bitset(X)}
                for x, i in exams.items():
                    if slot[x] <= i:
                        assert solve(order, omit=r) & x
                    else:
                        assert not solve(order, force=r) & x
                early = sum(x for x in home if slot[x] < home[x])
                late = sum(x for x in home if slot[x] > home[x])
                true = solve(order)
                lower = solve(order, force=j)
                assert not lower & late
                p = solve(order, omit=j | late)
                assert early & p == early
                assert not lower & ~p
                assert p == (early | solve(order, omit=j | late, force=early))
                err = (true & ~p).bit_count()
                assert err <= risk
                stats['orders'] += 1
                stats['tight positive'] += err == risk > 0


if __name__ == '__main__':
    check(test)
    uniform = tuple(min(3, s.bit_count()) for s in range(64))
    stats = Counter()
    test(3, uniform, uniform, stats)
    print('uniform', stats)

    # Tight factor of two between aligned-minor loss and bucket gap.
    from check_boundary import greedy
    cols = [1, 2, 4, 8, 14, 8, 5, 12]

    def rk(s):
        return len(greedy(cols, (), s))

    p = z = {7}
    for i, x in enumerate([1, 3, 0], 1):
        p = p | {3+i}
        z = z | {x}
        assert rk(p) == rk(z) == rk(p | z) == i+1
    best = 0
    for slots in product(range(4), repeat=4):
        p = set()
        saved = 0
        for i in range(4):
            a = {i+4}
            b = {x for x in range(4) if slots[x] == i}
            saved += rk(p | a) + rk(p | b) - rk(p) - rk(p | a | b)
            p |= a | b
        best = max(best, saved)
    assert best == 2
    print('rank four: gap 2, aligned after one contraction and one deletion')
