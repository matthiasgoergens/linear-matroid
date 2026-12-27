"""Four-element checks of score closure, forced ties and the error bound."""
from check_tight_lift import E, bits, orders, sets, matroids
from check_parallel_split import scan, matching
from random import Random

rng = Random(781063)


def squares(r):
    for s in sets:
        for b in bits:
            for x in bits:
                if x != b and r[s | b] == r[s | x] == r[s | x | b] == r[s]+1:
                    yield s, b, x


def close(g, sq):
    f = g.copy()
    for s, b, x in sq:
        for a in sets:
            if a & ~s == 0:
                f[b, a] = max(f[b, a], g[x, s | b])
    return f


def prefixes(order):
    s = 0
    out = {}
    for x in order:
        out[x] = s
        s |= x
    return out


def scores():
    # Arbitrary maxima of down-set proposals, independently per label.
    terms = {x: [(rng.randrange(E+1), rng.randrange(8)) for _ in bits] for x in bits}
    return {(x, s): max((v for a, v in terms[x] if not s & a), default=0)
            for x in bits for s in sets}


def verify(r, sq, g):
    f = close(g, sq)
    assert close(f, sq) == f
    assert all(f[b, s] >= f[x, s | b] for s, b, x in sq)
    for order, pre in contexts:
        base = scan(r, order)
        def reorder(h):
            return scan(r, sorted(order, key=lambda x: -h[x, pre[x]]))
        assert reorder(f) == base
        h = reorder(g)
        if base == h:
            continue
        # Only charge edges across actually wrong labels. Require a
        # local failure witnessed somewhere between the two contexts.
        edges = {(b, x) for s, b, x in sq
                 if b & base & ~h and x & h & ~base
                 and not pre[b] & ~s and not (s | b) & ~pre[x]
                 and g[b, s] < g[x, s | b]}
        assert (base & ~h).bit_count() <= matching(edges)


if __name__ == '__main__':
    contexts = [(order, prefixes(order)) for order in orders]
    count = 0
    for bases in matroids():
        r = [max((a & b).bit_count() for b in bases) for a in sets]
        sq = list(squares(r))
        # Singleton proposals, testing the component formula by circuits.
        for y in bits:
            f = close({(x, a): int(x == y) for x in bits for a in sets}, sq)
            for b in bits:
                for a in sets:
                    if a & b:
                        continue
                    linked = any(c & b and c & y and not c & a
                                 and r[a | c] < r[a] + c.bit_count()
                                 and all(r[a | (c ^ i)] == r[a]+c.bit_count()-1
                                         for i in bits if c & i) for c in sets)
                    assert f[b, a] == (b == y or linked)
        for _ in range(32):
            verify(r, sq, scores())
            count += len(contexts)
    print(count, 'order tests plus all singleton proposals on 68 matroids')
