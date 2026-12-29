"""Check the hole-only message for every choice of known addresses."""
from collections import Counter
from itertools import product

from check_span_forecast import matroids, greedy
from check_span_grid import profile


def components(vertices, edges):
    parts = {frozenset([x]) for x in vertices}
    for x, y in edges:
        a = next(s for s in parts if x in s)
        b = next(s for s in parts if y in s)
        parts -= {a, b}
        parts.add(a | b)
    return sorted(parts, key=min)


def check(rank, b, k, stats):
    n = len(b)
    labels = set(range(n))
    true = profile(rank, dict(enumerate(b)), n, k)
    opt = set(greedy(rank, sorted(labels, key=lambda x: (b[x], -x))))
    bases = [s for s in range(1 << n) if rank[s] == s.bit_count() == rank[-1]]
    for mask in range(1 << n):
        holes = {x for x in labels if mask >> x & 1}
        known = {x:b[x] for x in labels - holes}
        bits = sum(1 << x for x in opt & holes)
        base = min((s for s in bases if s & mask == bits),
                   key=lambda s:sum(v for x,v in known.items() if s >> x & 1))
        g = {x for x in labels if base >> x & 1}
        stats['different completion'] += (g != opt)
        edges = [(x,y) for x in g for y in labels-g
                 if base ^ (1 << x) ^ (1 << y) in bases]
        assert all(b[x] <= b[y] for x,y in edges)
        internal = [(x,y) for x,y in edges if b[x] == b[y]]
        full = components(labels, internal)
        hh = [(x,y) for x,y in internal if x in holes and y in holes]
        parts = components(holes, hh)
        # Check the anchor step after the forest lemma recovers parts.
        marked = set()
        payload = []
        for s in parts:
            ends = [x for x in s if any(x in e and not set(e) <= holes for e in internal)]
            if ends:
                marked.add(min(ends))
            elif s & g:
                payload.append(b[min(s)])
        assert len(payload) == sum(1 for s in full if s <= holes and s & g)
        decoded = known.copy()
        it = iter(payload)
        for s in parts:
            if s & marked:
                x, = s & marked
                values = [known[y] for e in edges if x in e for y in e if y in known]
                v = (min if x in g else max)(values)
                stats['anchor'] += 1
                stats['multiple dates'] += len(set(values)) > 1
            elif s & g:
                v = next(it)
            else:
                continue
            decoded.update(dict.fromkeys(s, v))
        assert profile(rank, {x:decoded[x] for x in g}, n, k) == true
        stats['cases'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n in range(1,5):
        for rank in matroids(n):
            for b in product(range(1,4), repeat=n):
                check(rank, b, 3, stats)
    print(stats)
