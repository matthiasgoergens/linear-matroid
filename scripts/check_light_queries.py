"""Check the light-child three-row algorithm against rank-oracle greedy.

marked_cells supplies the split nodes by a reference tree. splitters uses
the actual table searches with batch extrema oracles. No RAM bound tested.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from random import Random

from check_boundary import greedy
from check_triple_table import marked_cells, splitters


def check(rank, basis, order, rng, count):
    B = frozenset(basis)
    r = len(B)

    def reference(J):
        base = B.difference(J)
        picked = []
        for x in order:
            if rank(base | {x}) > len(base):
                picked.append(x)
                base |= {x}
        return picked

    def full(J, *labels):
        return rank(B.difference(J).union(labels)) == r

    groups = defaultdict(list)
    for i in B:
        w = next((x for x in order if full([i], x)), None)
        if w is not None:
            groups[w].append(i)
    symbols = {}
    for w, group in groups.items():
        for i in group:
            row = {-1: w}
            for x in order:
                row[x] = frozenset(j for j in group if j == i or not full([i, j], w, x))
            symbols[i] = row

    stored = list(symbols.values())
    queries = []
    internal = []
    got = set(groups)
    pair_dates = got | splitters(stored, [], order, rng)
    for w, group in groups.items():
        for z, children in marked_cells(group, w, groups, order, full):
            # Id None denotes the optional child G_z.
            if z in groups:
                children.update((k, None) for k in groups[z])
            sizes = Counter(children.values())
            top, runner = (c for c, _ in sizes.most_common(2))
            heavy = {i for i, c in children.items() if c == top}
            light = set(children) - heavy
            if top is None:
                cell = frozenset(groups[z])
                tag = z
            else:
                cell = symbols[next(iter(heavy))][z]
                tag = w
                count['eligible outside split'] += len(cell - heavy)
            assert heavy <= cell and light.isdisjoint(cell)

            for i in light:
                if len(sizes) < 4 or children[i] == runner:
                    continue
                others = [j for j in light if children[i] != children[j]]
                if len(others) < 2:
                    continue
                count['pivots'] += 1
                # Contract the nominee of i. All remaining rows in
                # others now nominate the other one of w,z.
                key = len(internal)
                for j in others:
                    assert reference([i, j]) == [w, z]
                    row = {-1: key}
                    for x in order:
                        row[x] = frozenset(k for k in others if k == j or
                                           not full([i, j, k], w, z, x))
                    internal.append(row)

            for i, j in combinations(light, 2):
                if children[i] == children[j]:
                    continue
                count['G_z heavy' if top is None else 'G_w heavy'] += 1
                row = {-1: tag}
                for x in order:
                    bad = {k for k in cell if not full([i, j, k], w, z, x)}
                    # Lift the unique failing class from cell back to
                    # its entire stored group, using empty for no match.
                    values = {symbols[k][x] for k in bad}
                    assert len(values) <= 1
                    row[x] = next(iter(values), frozenset())
                    assert bad == cell.intersection(row[x])
                    if x in (w, z):
                        assert bad == cell
                    if row[x] - cell:
                        count['proper lifts'] += 1
                if top is not None:
                    assert row[z] == cell
                    assert row[w] == frozenset(group)
                queries.append(row)
                for k in groups[tag]:
                    d = next((x for x in order if row[x] != symbols[k][x]), None)
                    if k in heavy:
                        assert reference([i, j, k]) == [w, z] + ([] if d is None else [d])
                    else:
                        assert d in pair_dates

    got |= splitters(stored, queries, order, rng)
    got |= splitters(internal, [], order, rng)
    expected = set()
    for size in (1, 2, 3):
        for J in combinations(B, size):
            expected.update(reference(J))
            count['projections'] += 1
        if size == 2:
            assert pair_dates == expected
    assert got == expected, (B, order, got, expected)
    count['additional winners'] += len(got - pair_dates)
    count['instances'] += 1


def ternary_rank(cols):
    @lru_cache(None)
    def rank(S):
        pivots = {}
        for i in S:
            v = cols[i]
            for p in range(len(v)):
                if v[p] == 0:
                    continue
                if p not in pivots:
                    pivots[p] = [(v[p]*a) % 3 for a in v]
                    break
                v = [(a - v[p]*b) % 3 for a, b in zip(v, pivots[p])]
        return len(pivots)
    return rank


def main():
    rng = Random(54726)
    count = Counter()
    pairs = [frozenset((2*i, 2*i+1)) for i in range(4)]
    holes = {a | b for a, b in combinations(pairs, 2)} - {pairs[2] | pairs[3]}

    def vamos(S):
        return min(4, len(S)) - (S in holes)

    for B in combinations(range(8), 4):
        if vamos(frozenset(B)) == 4:
            for order in permutations(set(range(8)) - set(B)):
                check(vamos, B, order, rng, count)
    print('Vámos:', dict(count))

    for p in (2, 3):
        count.clear()
        for _ in range(1200):
            r = rng.randint(3, 10)
            m = rng.randint(1, 2*r)
            if p == 2:
                cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(m)]

                @lru_cache(None)
                def rank(S):
                    return len(greedy(cols, (), S))
            else:
                cols = [[int(i == j) for i in range(r)] for j in range(r)]
                cols += [[rng.randrange(p) for _ in range(r)] for _ in range(m)]
                rank = ternary_rank(cols)
            check(rank, range(r), rng.sample(range(r, r+m), m), rng, count)
        print(f'GF({p}):', dict(count))
        assert count['G_w heavy'] and count['G_z heavy'] and count['additional winners']
        assert count['eligible outside split'] and count['proper lifts']
        assert bool(count['pivots']) == (p == 3)


if __name__ == '__main__':
    main()
