"""Exhaustive release checks for small binary representations."""
from itertools import combinations
from random import Random


def projections(r, cols):
    def solve(mask):
        piv = {}
        ans = set()
        for j, v in enumerate(cols):
            a = mask & v
            while a:
                k = a.bit_length()
                if k not in piv:
                    piv[k] = a
                    ans.add(j)
                    break
                a ^= piv[k]
        assert len(ans) == mask.bit_count()
        return ans
    return [solve(m) for m in range(1 << r)]


def check(r, cols):
    f = projections(r, cols)
    full = len(f)-1
    widths = {}
    for x in f[-1]:
        # Minimal kills are complements of maximal releases missing x.
        widths[x] = max(r-s.bit_count() for s, a in enumerate(f)
                        if x not in a and all(x in f[s | (1 << i)]
                                              for i in range(r) if not (s >> i & 1)))
    def minimal(x, d):
        return [s for s, a in enumerate(f) if not s & d and x in f[d | s]
                and all(x not in f[d | (s ^ (1 << i))]
                        for i in range(r) if s >> i & 1)]
    def disjoint(ms):
        return all(not a & b for a, b in combinations(ms, 2))
    width = max(widths.values())
    assert (width <= 2) == all(disjoint(minimal(x, 0)) for x in f[-1])
    d = 0
    while d != full:
        group = {}
        for i in range(r):
            if d >> i & 1:
                continue
            x, = f[d | (1 << i)] - f[d]
            group.setdefault(x, []).append(i)
        u = set().union(*(a for s, a in enumerate(f) if (s & ~d).bit_count() <= 2))
        w = u - f[d]
        assert 2*(r-d.bit_count()) <= len(group) + sum(widths[x] for x in w)
        if max(map(len, group.values())) > 3:
            assert width > 3
            break
        assigned = {x: {} for x in group}
        unseen = w - group.keys()
        for x, rows in group.items():
            for i, j in combinations(rows, 2):
                p = (1 << i) | (1 << j)
                y, = f[d | p] - f[d] - {x}
                if y in unseen:
                    assigned[x][y] = p
                    unseen.remove(y)
        assert not unseen
        e = d
        for x, rows in group.items():
            a = assigned[x]
            e |= (1 << rows[0] if not a else next(iter(a.values())) if len(a) == 1
                  else sum(1 << i for i in rows))
        assert f[e] == u
        if width <= 2:
            for x in f[-1] - u:
                for j in minimal(x, d):
                    assert 3 * (j & ~e).bit_count() <= j.bit_count()
        d = e
    return width


def main():
    cols = [15, 240, 51, 3, 1, 4, 16, 64] + [1 << i for i in range(8)]
    f = projections(8, cols)
    u = set().union(*(a for s, a in enumerate(f) if s.bit_count() <= 2))
    assert u == {0, 1, 2, 4, 5, 6, 7} and u not in f and check(8, cols) == 4
    rng = Random(418)
    counts = {}
    for _ in range(1200):
        r = rng.randrange(1, 9)
        a = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(r)]
        rng.shuffle(a)
        w = check(r, a)
        counts[w] = counts.get(w, 0) + 1
    print('Width-four obstruction and 1200 random instances passed', counts)


if __name__ == '__main__':
    main()
