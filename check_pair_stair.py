"""Extract and check witnesses for the two unavoidable paired minors.

Each input pair is (a,b), with a the basis representative.
Return (type, contracted set, retained pairs), deleting the remainder.
The numerical theorem guarantees success only above its size threshold.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random


def union(pairs):
    return frozenset(x for pair in pairs for x in pair)


def bases(pairs):
    return frozenset(a for a, _ in pairs)


def witness(rank, pairs, h, t, stats, contracted=frozenset()):
    if not pairs:
        return None
    if t == 1:
        return 'sum', contracted, pairs[:1]
    old = pairs[:1]
    tail = pairs[1:]
    while len(old) < h:
        m = len(old)
        p = union(old)
        base = contracted | bases(tail)
        # The entire tail basis is independent over the old pairs.
        tests = [frozenset(x) for x in combinations(p, m-1)
                 if rank(base | set(x)) == rank(base)+m-1]
        bad = defaultdict(list)
        for j, pair in enumerate(tail):
            for test in tests:
                if rank(base | test | {pair[1]}) == rank(base)+m-1:
                    bad[test].append(pair)
                    break
            else:
                contracted |= bases(tail[:j])
                old = old + [pair]
                tail = tail[j+1:]
                stats['extension'] += 1
                break
        else:
            for group in sorted(bad.values(), key=len, reverse=True):
                # Find the longest run of zero increments.
                ranks = [rank(base | union(group[:i]))-rank(base)
                         for i in range(len(group)+1)]
                assert ranks[-1] < m
                start = max(range(len(ranks)), key=lambda i: ranks.count(ranks[i]))
                stop = start+ranks.count(ranks[start])-1
                if stop == start:
                    continue
                s = union(group[:start])
                rest = group[start:stop]
                c = contracted | (bases(tail)-bases(group[:stop]))
                assert rank(c | s | union(rest)) == rank(c | s | bases(rest))
                f = [rank(c | union(old[:i]) | s)-rank(c | union(old[:i]))
                     for i in range(m+1)]
                i = next(i for i in range(m) if f[i] == f[i+1])
                stats['split'] += 1
                ans = witness(rank, rest, h, t-1, stats, c | s | bases(old))
                if ans is None:
                    continue
                kind, d, keep = ans
                if kind == 'stairs':
                    return ans
                return kind, (d-bases(old)) | bases(old[:i]), [old[i]]+keep
            return None
    return 'stairs', contracted, old


def check(rank, n, h, t, stats):
    pairs = [(2*i, 2*i+1) for i in range(n)]
    rank = lru_cache(None)(rank)
    result = witness(rank, pairs, h, t, stats)
    if result is None:
        assert n < (1 + h*h*4**h)**(t-1)
        stats['below threshold, no witness'] += 1
        return
    kind, c, keep = result
    assert not c & union(keep)
    assert len(keep) == (h if kind == 'stairs' else t)
    for flags in product(range(4), repeat=len(keep)):
        x, want = set(), 0
        for i, ((a, b), bit) in enumerate(zip(keep, flags)):
            if bit & 1:
                x.add(a)
            if bit & 2:
                x.add(b)
            if kind == 'stairs':
                want = min(i+1, want+bit.bit_count())
            else:
                want += int(bool(bit))
        assert rank(c | x)-rank(c) == want, (result, flags)
    stats[kind] += 1


def matrix(n, entries, q):
    data = iter(entries)
    cols = []
    for j in range(n):
        unit = [int(i == j) for i in range(n)]
        cols.extend([unit, [next(data) for _ in range(j)] + unit[j:]])

    def rank(x):
        pivots = {}
        for a in x:
            v = cols[a]
            for i in range(n):
                if not v[i]:
                    continue
                if i not in pivots:
                    pivots[i] = [z*pow(v[i], -1, q) % q for z in v]
                    break
                v = [(u-v[i]*z) % q for u, z in zip(v, pivots[i])]
        return len(pivots)
    return rank


if __name__ == '__main__':
    stats = defaultdict(int)
    rng = Random(728)
    for q in (2, 3):
        for coeff in product(range(q), repeat=6):
            check(matrix(4, coeff, q), 4, 3, 2, stats)
    for _ in range(300):
        q = rng.choice([2, 3, 5, 11])
        coeff = [rng.randrange(q) for _ in range(28)]
        check(matrix(8, coeff, q), 8, 4, 3, stats)
    print(dict(stats))
    guaranteed = defaultdict(int)
    for _ in range(12):
        # The sharper bound for h=t=2 is 1 + (1+4) = 6.
        check(matrix(6, [rng.randrange(2) for _ in range(15)], 2), 6, 2, 2, guaranteed)
    assert guaranteed['sum'] + guaranteed['stairs'] == 12
    examples = defaultdict(int)
    for n in (5, 8, 12):
        check(lambda x: len({v//2 for v in x}), n, 4, 4, examples)
        def nested(x):
            r = 0
            for i in range(n):
                r = min(i+1, r + len(x & {2*i, 2*i+1}))
            return r
        check(nested, n, 4, 4, examples)
    assert examples['sum'] == examples['stairs'] == 3
    print(dict(examples))
