"""Check the structural lemmas of UNION_ROUTES.md by direct colourings."""
from collections import Counter
from itertools import permutations
from random import Random
from check_union_pilot import binary_ranks


def bits(s):
    while s:
        x = s & -s
        yield x
        s ^= x


def subsets(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a-1) & s


def colour(tables):
    # No use of the rank formula. Store a canonical witness per union.
    acc = {0: ()}
    for rank in tables:
        tmp = {}
        for a, parts in acc.items():
            for b in subsets((len(rank)-1) ^ a):
                if rank[b] == b.bit_count():
                    tmp.setdefault(a | b, parts + (b,))
        acc = tmp
    return acc


def greedy(order, feasible):
    a = 0
    for x in order:
        if (a | x) in feasible:
            a |= x
    return a


def world(order, core, cost, bases, tables):
    basis = greedy(order, bases)
    g = basis & core
    parts = tuple(z & core for z in bases[basis])
    tight = [s for s in subsets(core) if cost[s] == (s & g).bit_count()]
    assert core in tight and basis | core == len(cost)-1
    pos = {x: i for i, x in enumerate(order)}
    time = {}
    for x in bits(core):
        req = core
        for s in tight:
            if s & x:
                req &= s
        time[x] = max(pos[z] for z in bits(req))
        assert time[x] >= pos[x]
        if not x & g:
            assert pos[x] == time[x]
    local = []
    for part, rank in zip(parts, tables):
        seq = sorted(bits(core), key=lambda z: (time[z], not part & z, z))
        assert part == greedy(seq, {s for s in subsets(core) if rank[s] == s.bit_count()})
        local.append({z: i for i, z in enumerate(seq)})
    return basis, parts, pos, local


def check(tables, rng, stats):
    E = len(tables[0])-1
    bases = colour(tables)
    cost = [sum(r[s] for r in tables) for s in range(E+1)]
    U = min(subsets(E), key=lambda s: cost[s]-s.bit_count())
    opt = max(x.bit_count() for x in bases)
    assert cost[U]+(E ^ U).bit_count() == opt
    proxies = [[min(r[-1], (s & sum(x for x in bits(E) if r[x])).bit_count())
                for s in range(E+1)] for r in tables]
    prox = colour(proxies)
    err = sum(max(a-b for a, b in zip(p, r)) for p, r in zip(proxies, tables))
    labels = list(bits(E))
    for _ in range(20):
        orders = [rng.sample(labels, len(labels)) for _ in range(2)]
        G, I, P, p = world(orders[0], U, cost, bases, tables)
        H, J, Q, q = world(orders[1], U, cost, bases, tables)
        pred = greedy(orders[0], prox)
        assert (pred & ~G).bit_count() <= err and (G & ~pred).bit_count() <= err
        arc = {}
        for i, r in enumerate(tables):
            a, b = I[i], J[i]
            def symmetric(x, y):
                return r[(a ^ x) | y] == r[U] == r[(b ^ y) | x]
            left, right = list(bits(a & ~b)), list(bits(b & ~a))
            for x in bits(a & b):
                arc[x] = (x, i, True)
            # Alternate full inversions and maximum symmetric partial matchings.
            choices = [list(zip(left, perm)) for perm in permutations(right)]
            rng.shuffle(choices)
            if rng.randrange(2):
                best = max(choices, key=lambda pairs: sum(symmetric(x, y) for x, y in pairs))
                for x, y in best:
                    if symmetric(x, y):
                        arc[x] = (y, i, True)
                    else:
                        stats['local defects'] += 1
            else:
                pairs = next(m for m in choices if all(p[i][x] < p[i][y] and
                                                        q[i][y] < q[i][x] for x, y in m))
                for x, y in pairs:
                    arc[x] = (y, i, symmetric(x, y))
        used = set()
        for x in bits(G & ~H):
            y = x
            colours = []
            pure = True
            while y in arc:
                assert y not in used
                used.add(y)
                y, i, good = arc[y]
                pure &= good
                colours.append(i)
            if not y & H or y & G:
                stats['broken paths'] += 1
                continue
            assert P[x] < P[y] and Q[y] < Q[x]
            swap = ((G ^ x) | y) in bases and ((H ^ y) | x) in bases
            assert not pure or swap
            stats['surviving paths'] += 1
            stats['repeated operand'] += len(set(colours)) < len(colours)
            stats['nonexchange inversion'] += not swap
        stats['orders paired'] += 1


if __name__ == '__main__':
    rng = Random(90223)
    stats = Counter()
    for _ in range(500):
        n = rng.randrange(5, 10)
        tables = []
        for j in range(rng.randrange(1, 4)):
            d = rng.randrange(1, 1 + n//2)
            tables.append(binary_ranks([rng.randrange(1 << d) for _ in range(n)]))
        check(tables, rng, stats)
    print(dict(stats))
