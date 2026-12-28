"""Check arbitrary two-base counts, all antichains and the staircase obstruction."""
from collections import Counter
from check_reservation_paths import families


def check():
    stats = Counter()
    bits = [1 << i for i in range(6)]
    sets = range(64)
    for bases in families():
        if not any(63 ^ b in bases for b in bases):
            continue
        stats['matroids'] += 1
        rank = [max((b & x).bit_count() for b in bases) for x in sets]
        g = max(bases, key=lambda b: [bool(i & b) for i in bits])
        for twice, once in {(a & b, a ^ b) for a in bases for b in bases}:
            stats['counts'] += 1
            def c(x):
                return 2*(x & twice).bit_count() + (x & once).bit_count()
            tight = [x for x in sets if c(x) == 2*rank[x]]
            face = [b for b in bases if all((b & x).bit_count() == rank[x] for x in tight)]
            k = [max((b & x).bit_count() for b in face) for x in sets]
            arcs = [(i, j) for i in bits for j in bits if i > j and
                    all(not (x & j) or x & i for x in tight)]
            for a in sets:
                p = sum({j for i, j in arcs if i & a})
                if p & a:
                    continue
                stats['antichains'] += 1
                q = p | sum(i for i in bits if a & i and k[p | i] > k[p])
                l = q ^ a
                for u in (q, l):
                    assert all(not i & u or j & u for i, j in arcs)
                assert 2*(k[q]-k[l]) + l.bit_count() == q.bit_count()+a.bit_count()
                assert (g ^ q).bit_count()+a.bit_count() <= 3+l.bit_count()-c(l)
                assert l.bit_count()-c(l) <= twice.bit_count()
    print(stats)


def staircase(m):
    # Check the actual tight sets and the minimum error over all closed sets.
    e = (1 << (2*m))-1
    g = e//3
    z = 1 << (2*m-2)
    prefixes = [(1 << (2*i))-1 for i in range(m+1)]
    tight = set()
    for x in range(e+1):
        r = min(i+(x & ~p).bit_count() for i, p in enumerate(prefixes))
        c = x.bit_count() - (x & 1) + bool(x & z)
        assert c <= 2*r
        if c == 2*r:
            tight.add(x)
    assert tight == {0, z, e-1, e}
    bits = [1 << i for i in range(2*m)]
    arcs = [(i, j) for i in bits for j in bits if i > j and
            all(not (x & j) or x & i for x in tight)]
    assert min((x ^ g).bit_count() for x in range(e+1)
               if all(not i & x or j & x for i, j in arcs)) == m-1


if __name__ == '__main__':
    check()
    for size in range(2, 10):
        staircase(size)
    print('staircase passed for 2 through 9 pairs')
