"""Check k-fold nominations, hidden contractions and prescribed extensions."""
from itertools import product
from random import Random
from check_release_screen import greedy, subsets


def check(cols, order, r, k):
    rows = frozenset(range(r))
    ground = frozenset(order)
    samples = subsets(ground)
    parts = subsets(rows)
    sub = {u: subsets(u) for u in parts}
    rank = {s: len(greedy(cols, order, set(), s)) for s in samples}
    answers = {u: greedy(cols, order, rows-u, ground) for u in parts}
    release = {}
    for s in samples:
        f = {x: k*(rank[s | (rows-x)]-len(rows-x)) for x in parts}
        q = {x: min(f[y]+len(x-y) for y in sub[x]) for x in parts}
        u = frozenset(i for i in range(r)
                      if q[frozenset(range(i+1))] > q[frozenset(range(i))])
        assert len(u) == q[rows]
        release[s] = u
    hidden = steps = hit = paid = 0
    for s in samples:
        u = release[s]
        for z in ground-s:
            w = release[s | {z}]
            assert u <= w and len(w-u) <= k
            steps += int(len(w-u) == k)
            # Add one row at a time via the fundamental cocircuit.
            base = (rows-u) | answers[u]
            got = answers[u].copy()
            for i in sorted(w-u):
                base = base-{i}
                y = next(y for y in order if rank[base | {y}] > len(base))
                got.add(y)
                base = base | {y}
            assert got == answers[w]
            paid += z in got
        paid += len(s & answers[u])
        hit += len(s & answers[u])
        # Contract a hidden space of rank at most one more than s.
        for t in [s, *(s | {z} for z in ground-s)]:
            covered = frozenset(x for c in parts if len(c) <= k for x in c
                                if rank[t | c] == rank[t | (c-{x})])
            assert len(covered-u) <= k*(rank[t]-rank[s])
            hidden += bool(covered-u)
    assert 2*hit == paid  # uniform sample
    return steps, hidden


if __name__ == '__main__':
    rng = Random(1701)
    runs = []
    for r in (3, 4):
        for extra in product(range(2**r), repeat=2):
            cols = [1 << i for i in range(r)] + list(extra)
            order = list(range(len(cols)))
            rng.shuffle(order)
            runs.append(check(cols, order, r, 3))
    print(len(runs), 'matrices,', sum(x for x, _ in runs), 'three-row jumps,',
          sum(y for _, y in runs), 'nonzero hidden losses')
