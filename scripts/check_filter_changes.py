"""Check toggled filters on binary matroids. Direct span tests stand in
for the parallel tree. The dual check reverses the order and swaps roles.
"""
from collections import Counter
from itertools import product
from random import Random


def ranks(cols):
    span = [frozenset({0})]
    for x in cols:
        span += [s | {a ^ x for a in s} for s in span]
    return [len(s).bit_length()-1 for s in span]


def trial(cols, rows, stats):
    r = ranks(cols)
    n = len(cols)
    e = (1 << n)-1
    bits = [1 << i for i in range(n)]
    dual = [a.bit_count()+r[e ^ a]-r[e] for a in range(e+1)]

    def win(rank, a, i):
        return rank[a | i] > rank[a]

    def keep(s):
        c = rows & ~s
        return sum(i for i in bits if win(r, (c & ~i) | (s & (i-1)), i))

    k = [keep(s) for s in range(e+1)]
    weight = [0]*n
    for s in range(e+1):
        changes = {(i, j) for j in bits for i in bits if (k[s] ^ k[s ^ j]) & i}
        assert not any(i == j for i, j in changes)
        for a, j in enumerate(bits):
            assert ((k[s] ^ k[s ^ j]) & s).bit_count() <= 1
            weight[a] += (k[s] ^ k[s ^ j]).bit_count()
        found = {(i, j) for i, j in changes if i & s}
        visits = 0
        for rank, front, winners, ids in [(r, rows, k[s], bits),
                                         (dual, e ^ rows, e ^ k[s], bits[::-1])]:
            c = front & ~s
            late = e & ~(front | s)
            movers = late | (s & front)
            before = 0
            for i in ids:
                if winners & i and late & i:
                    a = c | before
                    assert win(rank, a, i)
                    for j in ids:
                        if i == j or not ((late & winners) | (s & front)) & j:
                            continue
                        # The component reached by the threshold search.
                        if not win(rank, a | j, i):
                            visits += 1
                            if s & j or before & j or ids.index(j) < ids.index(i):
                                found.add((i, j))
                            else:
                                assert (j, i) in changes
                elif winners & c & i:
                    # A forced-front label loses iff its release in
                    # the new context wins in the reversed dual.
                    for j in ids:
                        if not movers & j:
                            continue
                        t = s ^ j
                        other = dual if rank is r else r
                        earlier = sum(ids[ids.index(i)+1:])
                        base = (e & ~front & ~t) | (t & earlier)
                        if win(other, base, i):
                            found.add((i, j))
                before |= s & i
        assert found == changes, (cols, rows, s, changes ^ found)
        assert visits <= 2*len(changes)
        stats['masks'] += 1
        stats['changes'] += len(changes)
        stats['visits'] += visits
    assert max(weight) <= 2*(e+1)
    stats['inputs'] += 1


if __name__ == '__main__':
    stats = Counter()
    for cols in product(range(4), repeat=4):
        for rows in range(16):
            trial(cols, rows, stats)
    rng = Random(401)
    for _ in range(100):
        trial([rng.randrange(16) for _ in range(8)], rng.randrange(256), stats)
    print(stats)
