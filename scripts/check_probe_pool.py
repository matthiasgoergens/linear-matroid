"""Unweighted outsider pools and the binary complete bipartite example."""
from itertools import permutations
from math import comb
from check_fractional_probes import check
from check_stable_probes import larger


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def audit(m, low, high, stats, d=3):
    X = (1 << d)-1
    E = (1 << (d+m))-1
    anchors = list(bits(E-X))
    dual = [s.bit_count()+high[E-s]-d for s in range(E+1)]
    # Patterns of elements escaping a flat on each shore.
    def patterns(r):
        return {sum(x for x in bits(X) if r[s | x] > r[s]) for s in range(E+1)}
    rectangles = {u & v for u in patterns(low) for v in patterns(dual)}
    pool = 0
    for x in bits(X):
        if any(x & h and not pool & h for h in rectangles):
            pool |= x
    assert pool.bit_count() < comb(2*m, m)
    assert all(not h or h & pool for h in rectangles)

    def full(j):
        return {(f, h) for f in range(0, E+1, X+1)
                if f.bit_count() == j.bit_count() and high[(X-j) | f] == d
                for h in range(0, E+1, X+1)
                if h.bit_count()+j.bit_count() == m and low[j | h] == m}

    bases = [full(j) for j in range(X+1)]
    all_bases = set.union(*bases)
    assert all_bases == set.union(*(bs for j, bs in enumerate(bases) if not j & ~pool))
    prefix_pool = 0
    for mask in range(0, E+1, X+1):
        for extra in [0, *bits((E-X) ^ mask)]:
            def score(pair):
                f, h = pair
                return (f & (mask | extra)).bit_count() + (h & mask).bit_count()
            _, j = max((score(pair), -j) for j, bs in enumerate(bases) for pair in bs)
            prefix_pool |= -j
    kept = set.union(*(bs for j, bs in enumerate(bases) if not j & ~prefix_pool))
    for order in permutations(anchors):
        def key(pair):
            return tuple(bool(col & y) for y in order for col in pair)
        assert max(all_bases, key=key) == max(kept, key=key)
        stats['orders'] += 1
    stats['strict pool'] += pool != X
    stats['tables'] += 1


def sharp(s, t):
    m = s+t
    edges = [(i, i) for i in range(m)]
    edges += [(i, j) for i in range(s) for j in range(s, m) for _ in range(2)]
    d = len(edges)
    # U has one outgoing incidence per column. Left null rows of V
    # are edge plus its target diagonal. These rows complete U.
    columns = [(1 << a) | sum(1 << h for h in range(m, d)
                              if i == h or i == edges[h][1])
               for i, (a, _) in enumerate(edges)]
    for j in range(m):
        v = 0
        for col, (_, b) in zip(columns, edges):
            if b == j:
                v ^= col
        assert v == 1 << j
    # Enumerate all partial matchings with prescribed left/right cover.
    results = {}

    def visit(i, f, h, used):
        if i == m:
            results.setdefault((f, h), []).append(used)
            return
        visit(i+1, f, h | (1 << i), used)
        for e, (a, b) in enumerate(edges):
            if a == i and not f >> b & 1:
                visit(i+1, f | (1 << b), h, used | (1 << e))
    visit(0, 0, 0, 0)
    for i in range(s):
        for j in range(s, m):
            order = [x for x in range(s) if x != i]+[j, i]+[x for x in range(s, m) if x != j]
            best = max(results, key=lambda pair: tuple(c >> x & 1 for x in order for c in pair))
            assert best == ((1 << m)-1-(1 << i), 1 << j)
            choices = sum(1 << e for e, edge in enumerate(edges) if edge == (i, j))
            assert all(mask & choices for mask in results[best])
    print('binary example', m, 'anchors,', d, 'outsiders,', s*t, 'forced edge groups')


if __name__ == '__main__':
    check(audit)
    larger(audit)
    for size in range(1, 6):
        sharp(size, size)
