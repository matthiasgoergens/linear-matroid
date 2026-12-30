"""Replay promotions with independent depth caps on random binary inputs.

Use frequent retries and high sampling rates to exercise discarded branches.
All paths and caps, including those for absent labels, are fixed before a run.
"""
from collections import Counter
from random import Random

from check_batch_compression import greedy, insert


def check(rng, depth, n):
    rows = set(range(6))
    cols = [1 << i for i in rows] + [rng.randrange(1, 64) for _ in range(n)]
    order = rng.sample(range(len(cols)), len(cols))
    outsiders = set(order) - rows
    cheap = {x: rows.intersection(order[:order.index(x)]) for x in outsiders}
    shape, caps = {}, {}

    def draw(level, minimum=0):
        # Length infinity with probability 1/3, otherwise geometric on 0,1,...
        while True:
            if rng.randrange(3) == 0:
                return float('inf')
            cap = level
            while rng.randrange(2):
                cap += 1
            if cap >= minimum:
                return cap

    def build(path):
        if len(path) == depth:
            return
        caps[path] = {x: draw(len(path)) for x in outsiders}
        shape[path] = rng.randrange(1, 4)
        for i in range(shape[path]):
            build(path + (i,))

    build(())

    def run():
        trace = []

        def solve(path, contracted, pool, kept):
            j = len(path)
            assert not pool & contracted
            if j == depth:
                return greedy(cols, order, contracted, rows | pool) - rows
            sample = {x for x in pool if all(caps[path[:a]][x] >= j + 1
                                             for a in range(j + 1))}
            added = set()
            for i in range(shape[path]):
                last = i + 1 == shape[path]
                d = contracted | added
                h = solve(path + (i,), d, sample, kept and last)
                winners = greedy(cols, order, d, rows | pool) - rows
                hits = set()
                for x in pool - added:
                    basis = {}
                    for z in d | h | cheap[x]:
                        insert(basis, cols[z])
                    if insert(basis, cols[x]):
                        hits.add(x)
                assert not hits & sample
                trace.append((path, i, hits, winners, kept))
                added |= hits
            return added | h

        solve((), set(), outsiders, True)
        return trace

    old = run()
    stats = Counter()
    for pos, (path, i, hits, _, kept) in enumerate(old):
        j = len(path)
        if not kept or j + 1 == depth:
            continue
        for y in hits:
            before = [caps[path[:a]][y] for a in range(j + 1)]
            assert min(before) == j
            c = next(a for a, cap in enumerate(before) if cap <= j + 1)
            stats['unchanged source' if before[c] == j + 1 else 'raised source'] += 1
            caps[path[:c]][y] = j + 1
            for a in range(c + 1, j + 1):
                caps[path[:a]][y] = draw(a, j + 2)

            new = run()
            diff = next(t for t in range(pos) if new[t][2] != old[t][2])
            p, _, changed, winners, retained = new[diff]
            assert len(p) == j + 1 and changed == old[diff][2] | {y}
            if p == path + (i,):
                assert y in winners
                stats['direct winner'] += 1
            else:
                assert not retained
                stopping_path = path + (shape[path] - 1,)
                a = next(t for t in range(j + 1) if p[t] != stopping_path[t])
                assert a >= c and p[a] < stopping_path[a]
                assert all(caps[path[:t]][y] >= j + 2 for t in range(a + 1, j + 1))
                stats[f'discarded at distance {j-a}'] += 1

            for a in range(c, j + 1):
                caps[path[:a]][y] = before[a]
    return stats


if __name__ == '__main__':
    rng = Random(3918)
    total = Counter()
    for _ in range(1000):
        total.update(check(rng, 4, 18))
    assert total['unchanged source'] and total['discarded at distance 2']
    print(dict(sorted(total.items())))
