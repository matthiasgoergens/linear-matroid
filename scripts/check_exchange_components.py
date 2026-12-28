"""Enumerate comparison histories on small matroid instances.

Sets are bit masks. A predecessor list gives the full strict down-set of
each label. For each instance test every compatible order and prefix.
Run python3 -B scripts/check_exchange_components.py.
"""
from itertools import combinations
from random import Random
from check_boundary import greedy


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x


def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask
    yield 0


def binary(cols):
    return [len(greedy(cols, (), [x.bit_length()-1 for x in bits(s)]))
            for s in range(1 << len(cols))]


def ideals(pred, ground):
    return {s for s in subsets(ground)
            if all(pred[x.bit_length()-1] & ground & ~s == 0 for x in bits(s))}


def components(rank, ground, available):
    parts = set(bits(ground))
    for s, choices in available.items():
        for x, y in combinations(choices, 2):
            if rank[s | x] == rank[s | y] == rank[s | x | y] == rank[s]+1:
                merged = {p for p in parts if p & (x | y)}
                parts.difference_update(merged)
                parts.add(sum(merged))
    return parts


def extend_rank(c, f):
    r = {a: min(v + (a & ~j).bit_count() for j, v in f.items())
         for a in subsets(c)}
    assert r[0] == 0
    assert all(r[j] == f[j] for j in f)
    for a in r:
        for x in bits(c ^ a):
            assert r[a] <= r[a | x] <= r[a]+1
            for y in bits(c ^ a ^ x):
                assert r[a | x] + r[a | y] >= r[a] + r[a | x | y]
    return r


def check(rank, pred, expected=None):
    ground = len(rank)-1
    ok = ideals(pred, ground)
    available = {s: [x for x in bits(ground ^ s) if s | x in ok]
                 for s in ok}
    parts = components(rank, ground, available)
    if expected is not None:
        assert parts == expected
    # All possible greedy sets at each ideal, with path counts.
    paths = {s: {} for s in available}
    paths[0][0] = 1
    for s in sorted(available):
        for x in available[s]:
            nxt = paths[s | x]
            for b, count in paths[s].items():
                z = b | x if rank[s | x] > rank[s] else b
                nxt[z] = nxt.get(z, 0) + count
    local = {}
    minor_failure = False
    for c in parts:
        f = {}
        for s, states in paths.items():
            assert states
            for b in states:
                v = (b & c).bit_count()
                assert f.setdefault(s & c, v) == v
        assert set(f) == ideals(pred, c)
        local[c] = extend_rank(c, f)
        for b in paths[ground]:
            outside = b & ~c
            if any(rank[j | outside] - rank[outside] != v for j, v in f.items()):
                minor_failure = True

    # Compare the greedy decision on every transition in the prefix DAG.
    # This checks each label of every extension, even if prefixes coalesce.
    for s, choices in available.items():
        for x in choices:
            c = next(p for p in parts if p & x)
            t = c & s
            assert rank[s | x] - rank[s] == local[c][t | x] - local[c][t]
    return sum(paths[ground].values()), minor_failure


def run():
    # In order x,b,y,d, impose b<y and x<d. The extension x,d,b,y
    # takes x,d. Contracting d would make y a loop, but b,y,x,d takes y.
    result = check(binary([1, 2, 3, 3]), [0, 0, 2, 1], {5, 10})
    assert result[1]
    results = [result]

    # Staircase with capacity i on the first i pairs. All earlier levels
    # precede both labels in a pair. Only within-pair swaps remain.
    for m in range(1, 6):
        prefixes = [(1 << (2*i))-1 for i in range(m+1)]
        ranks = [min(i + (s & ~p).bit_count() for i, p in enumerate(prefixes))
                 for s in range(1 << (2*m))]
        pred = [prefixes[i//2] for i in range(2*m)]
        results.append(check(ranks, pred, {3 << (2*i) for i in range(m)}))
        assert results[-1][0] == 2**m

    rng = Random(577)
    for n in range(2, 8):
        for trial in range(300):
            dim = rng.randrange(1, n+1)
            rank = binary([rng.getrandbits(dim) for _ in range(n)])
            pred = [0]*n
            order = rng.sample(range(n), n)
            for i, x in enumerate(order):
                for y in order[:i]:
                    if rng.randrange(10) < trial % 10:
                        pred[x] |= pred[y] | (1 << y)
            results.append(check(rank, pred))
    print(len(results), 'instances,', sum(t for t, _ in results), 'extensions,',
          sum(bad for _, bad in results), 'instances with a failed fixed minor')


if __name__ == '__main__':
    run()
