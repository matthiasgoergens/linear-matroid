"""Promote a label one level in a shared stack of samples.
Recompute all branches and check the first failure in execution order."""
from random import Random
from check_batch_compression import greedy, insert


def check(rng, depth, n):
    rows = set(range(6))
    cols = [1 << i for i in rows] + [rng.randrange(1, 64) for _ in range(n)]
    order = rng.sample(range(len(cols)), len(cols))
    v = set(order)-rows
    cheap = {x: rows.intersection(order[:order.index(x)]) for x in v}
    levels = {x: rng.getrandbits(depth).bit_length() for x in v}
    levels = {x: depth-h for x, h in levels.items()}
    shape = {}

    def build(path):
        if len(path) == depth:
            return
        shape[path] = rng.randrange(1, 4)
        for i in range(shape[path]):
            build(path+(i,))
    build(())

    def run():
        trace = []

        def solve(path, d, kept):
            j = len(path)
            pool = {x for x in v if levels[x] >= j}
            assert not pool & d
            if j == depth:
                return greedy(cols, order, d, rows | pool) - rows
            added = set()
            for i in range(shape[path]):
                last = i+1 == shape[path]
                h = solve(path+(i,), d | added, kept and last)
                winners = greedy(cols, order, d | added, rows | pool) - rows
                hits = set()
                for x in pool-added:
                    basis = {}
                    for z in d | added | h | cheap[x]:
                        insert(basis, cols[z])
                    if insert(basis, cols[x]):
                        hits.add(x)
                assert all(levels[x] == j for x in hits)
                trace.append((path, i, hits, winners, kept))
                added |= hits
            return added | h

        solve((), set(), True)
        return trace

    old = run()
    stats = [0]*6
    for path, i, hits, _, kept in old:
        j = len(path)
        if not kept or j+1 == depth:
            continue
        for y in hits:
            levels[y] += 1
            new = run()
            levels[y] -= 1
            a, b = next((a, b) for a, b in zip(old, new) if a[2] != b[2])
            p, _, changed, winners, retained = b
            assert len(p) == j+1 and changed == a[2] | {y} and y in changed
            assert p == path+(i,) or not retained
            if p == path+(i,):
                assert y in winners
            paid = any(k and y in l and y in g for _, _, l, g, k in new)
            if not paid and p[:-1] != path:
                stats[4] += 1
                def incoming(trace):
                    return {x for a0, idx, batch, _, kept0 in trace
                            if kept0 and len(a0) < j and idx+1 < shape[a0]
                            for x in batch}
                if incoming(old) != incoming(new):
                    stats[5] += 1
            stats[0 if retained else 1 if p == path+(i,) else 2 if y in winners else 3] += 1
    return stats


if __name__ == '__main__':
    rng = Random(2601)
    runs = [check(rng, 3, 12) for _ in range(500)]
    print('Kept, direct discarded, earlier winner, earlier loser, remote unpaid, changed input:',
          [sum(col) for col in zip(*runs)])
