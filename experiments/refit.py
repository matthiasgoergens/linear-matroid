"""Test the two neighbourhood scans in REFIT.md on binary matroids."""
from random import Random
from rank_split import rank


def trial(rng, d):
    # Two disjoint bases. Random linear extensions can interleave them.
    g, h = set(range(d)), set(range(d, 2*d))
    v = [1 << i for i in range(d)] * 2
    for _ in range(rng.randrange(1, 5*d)):
        i, j = rng.sample(sorted(h), 2)
        v[i] ^= v[j]

    def r(s):
        return rank(v[i] for i in s)

    def support(b, x):
        return {y for y in b if r(b - {y} | {x}) == len(b)}

    def order(b):
        deps = {x: support(b, x) for x in (g | h) - b}
        pos = {}
        while len(pos) < 2*d:
            live = [x for x in range(2*d) if x not in pos and
                    deps.get(x, set()) <= pos.keys()]
            pos[rng.choice(live)] = len(pos)
        return pos

    p, q = order(g), order(h)
    z = set(rng.sample(range(2*d), rng.randint(1, d//2)))
    u = (g | h) - z

    def greedy(pos, f):
        b = f.copy()
        for x in sorted(u, key=pos.get):
            if r(b | {x}) > len(b):
                b.add(x)
        return b - f

    def check(b, other, new, opposite, f):
        # Build old surviving partition directly, before changing basis.
        col = {x: x for x in u}
        for x in u-b:
            for y in support(b, x)-z:
                if other[x] < other[y]:
                    old, dest = col[x], col[y]
                    col = {i: dest if c == old else c for i, c in col.items()}
        t = (b-z)-new
        bill = r((b & z) | t)
        assert bill <= len(z)
        edges = {(x, y) for x in opposite-new for y in support(new | f, x) & (new-opposite)
                 if other[x] < other[y]}
        cross = {(x, y) for x, y in edges if col[x] != col[y]}
        for side in [0, 1]:
            covered = set()
            chosen = []
            for e in sorted(cross, key=lambda e: other[e[side]], reverse=bool(side)):
                if e[1-side] not in covered:
                    chosen.append(e)
                    covered.update(a[1-side] for a in edges if a[side] == e[side])
            if side:
                chosen.reverse()
            assert len(chosen) <= 4*bill
            for j, (_, y) in enumerate(chosen):
                for x, _ in chosen[:j]:
                    assert other[x] < other[y] and (x, y) not in edges
        return len(cross)

    total = 0
    for f in (set(), g & z, h & z):
        a, b = greedy(p, f), greedy(q, f)
        assert len(a-b) >= d-len(z)
        total += check(g, q, a, b, f) + check(h, p, b, a, f)
        if not f:
            both = bool(a-g and b-h)
    return total, both


if __name__ == '__main__':
    rng = Random(173)
    tests = [trial(rng, rng.randint(4, 14)) for _ in range(3000)]
    print(len(tests), 'instances,', sum(n for n, _ in tests), 'crossing incidences,',
          sum(b for _, b in tests), 'changed both winners under restriction')
