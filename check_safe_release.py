"""Check the safe projection algorithm over all masks of small examples."""
from check_release_fold import projections
from random import Random


def run(f, r, marked):
    d = z = 0
    live = [r]
    while (d | z) != (1 << r) - 1:
        add = 0
        seen = set()
        for i in range(r):
            bit = 1 << i
            if (d | z) & bit:
                continue
            x, = f[d | bit] - f[d]
            if x in marked:
                z |= bit
            elif x not in seen:
                seen.add(x)
                add |= bit
        assert f[d | add] == f[d] | {
            next(iter(f[d | 1 << i] - f[d])) for i in range(r) if add >> i & 1}
        d |= add
        live.append(r - (d | z).bit_count())
    return d, live


def check(cols, r):
    f = projections(r, cols)
    winners = sorted(f[-1])
    widths = {}
    for x in winners:
        widths[x] = max(r-s.bit_count() for s, a in enumerate(f)
                        if x not in a and all(x in f[s | (1 << i)]
                                              for i in range(r) if not (s >> i & 1)))
    two = max(widths.values()) <= 2
    terms = {x: [s for s, a in enumerate(f) if x in a and
                 all(x not in f[s ^ (1 << i)] for i in range(r) if s >> i & 1)]
             for x in winners}
    if two:
        tree = {}
        for x in winners:
            ends = [(s & -s).bit_length()-1 for s in terms[x]]
            tree[x] = ends if len(ends) == 2 else ends + [r]
    totals = {}
    for mask in range(1 << r):
        marked = {x for i, x in enumerate(winners) if mask >> i & 1}
        d, live = run(f, r, marked)
        assert f[d].isdisjoint(marked)
        assert all(not f[d | 1 << i].isdisjoint(marked)
                   for i in range(r) if not d >> i & 1)
        assert len(marked) <= r - d.bit_count() <= sum(widths[x] for x in marked)
        possible = set().union(*(a for a in f if a.isdisjoint(marked)))
        blocked = {}
        for x in possible - f[d]:
            c = next(c for c in terms[x] if f[c].isdisjoint(marked))
            blocked[x] = set()
            for i in range(r):
                if (c & ~d) >> i & 1:
                    y, = f[d | 1 << i] - f[d]
                    a = next(a for a in terms[y] if a & ~(d | 1 << i) == 0)
                    assert a & c and a & ~c and c & ~a
                    blocked[x].add(a)
        for sub in range(1, 1 << len(blocked)):
            assert len(set().union(*(v for i, v in enumerate(blocked.values())
                                     if sub >> i & 1))) >= sub.bit_count()
        if two:
            cc = list(range(r+1))
            freeze = 0
            for x, (i, j) in tree.items():
                for a, b in ([(i, r), (j, r)] if x in marked else [(i, j)]):
                    if cc[a] == cc[b]:
                        continue
                    if x in marked:
                        freeze |= 1 << a
                    cc = [cc[b] if t == cc[a] else t for t in cc]
            assert f[-1-freeze] == possible
            assert f[d] == possible
            for k, m in enumerate(live):
                totals[k] = totals.get(k, 0) + m
    for k, m in totals.items():
        if m:
            assert (1 << k) <= r
            assert m <= (r >> k) * (1 << (r - (1 << k) + 1))
    return two


def main():
    rng = Random(481)
    n = masks = 0
    for _ in range(400):
        r = rng.randrange(1, 8)
        a = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(r)]
        rng.shuffle(a)
        n += check(a, r)
        masks += 1 << r
    assert check([3, 12, 48, 192, 5, 80, 17] + [1 << i for i in range(8)], 8)
    # Width three. The first column touches three coordinates. Two pairs
    # have different second winners, and a bad pair blocks one more row.
    f = projections(3, [7, 1, 2, 1, 2, 4])
    assert run(f, 3, {1})[0] == 1 and f[6] == {0, 2}
    print('Passed', masks+256, 'masks,', n+1, 'width-two or smaller instances')


if __name__ == '__main__':
    main()
