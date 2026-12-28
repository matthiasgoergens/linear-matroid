"""Check hidden quotient discovery on perturbed binary columns.

The layer search uses scans instead of shared maxima. Hidden data is used
only for assertions, bounds and checking a feasible certificate exists.
"""
from itertools import combinations
from random import Random
from check_circuit_birth import binary


def layers(rank, rows, x, pos, k, include=False):
    # rank on the dual of the row restriction (possibly including x).
    ground = rows | {x} if include else rows

    def dual(a):
        return len(a) + rank(ground - a) - rank(ground)

    remaining, cheap, picked = rows.copy(), set(), set()
    for _ in range(k+1):
        layer = set()
        while True:
            options = {b for b in remaining if dual(layer | {b}) > dual(layer)}
            if not options:
                break
            b = max(options, key=pos.get)
            if pos[b] < pos[x]:
                cheap.update(options)
                break
            layer.add(b)
            remaining.remove(b)
        picked.update(layer)
        if not layer:
            break
    return cheap, picked


def find(rank, rows, x, pos, k):
    cheap, picked = layers(rank, rows, x, pos, k, include=True)
    for size in range(min(k, len(picked))+1):
        for part in combinations(picked, size):
            s = cheap | set(part)
            if rank(s | {x}) == rank(s):
                return cheap, set(part)
    return None


def trial(rng, r, m, d):
    rows = set(range(r))
    cols = set(range(r, r+m))
    noise = [rng.randrange(1, 1 << r) for _ in range(d)]
    data = [1 << b for b in range(r)]
    order = rng.sample(range(r+m), r+m)
    pos = {x: i for i, x in enumerate(order)}
    low = {x: {b for b in rows if pos[b] < pos[x]} for x in cols}
    raw, prior, target = {}, {}, {}
    for x in sorted(cols):
        base = rng.randrange(1 << r) if r < 8 else sum(1 << b for b in rng.sample(range(r), 2))
        v = base
        for u in noise:
            if rng.randrange(2):
                v ^= u
        data.append(v)
        raw[x] = {b for b in rows - low[x] if (base >> b) & 1}
        prior[x] = {y for y in cols if pos[y] < pos[x] and rng.randrange(2)}

    M = binary(data)
    aux = binary(data + noise)
    extra = set(range(r+m, r+m+d))
    N = lambda a: aux(a | extra) - aux(extra)
    h = max(len(t) for t in raw.values())
    s = max(N(low[x] | prior[x]) - N(low[x]) for x in cols)
    for x in cols:
        t = raw[x].copy()
        for b in raw[x]:
            a = low[x] | prior[x] | (t - {b})
            if N(a | {x}) == N(a):
                t.remove(b)
        target[x] = t

    A = set()
    K = h*(d+1)
    while True:
        P = lambda a: M(a | A) - M(A)
        learned = {x: find(P, rows, x, pos, K) for x in cols - A}
        failed = {x for x in learned if learned[x] is None}
        if not failed:
            break
        A.add(min(failed, key=pos.get))
        assert len(A) <= d
    J = lambda a: N(a | A) - N(A)
    k = max(map(len, target.values()))
    witnesses = {}
    for x in learned:
        ys = (prior[x] | {x}) - A
        pool = set().union(*(learned[y][1] for y in ys))
        w = pool - low[x]
        assert len(w) <= K*(s+d+1)*(1+d)
        cert = (pool - w).union(*(learned[y][0] for y in ys))
        f = w | target[x]
        more, _ = layers(P, rows, x, pos, len(w) + k)
        cert.update(more)
        assert cert <= low[x]
        assert P(cert | f)-P(cert) == P(low[x] | f)-P(low[x])
        witnesses[x] = cert, f

    # The first q dearest of each circuit are covered by q dual layers.
    q = max((len(f) for _, f in witnesses.values()), default=0)
    Z = set()
    for _ in range(q):
        used = set()
        for b in sorted(rows - Z, key=pos.get, reverse=True):
            if J(rows - used - {b}) == J(rows - used):
                used.add(b)
        Z.update(used)
        if not used:
            break
    assert len(Z) <= 2*d*q
    for x, (cert, f) in witnesses.items():
        a = cert | prior[x] | target[x] | (Z & f)
        assert P(a | {x}) == P(a)
    return len(A), sum(len(f - Z) for _, f in witnesses.values())


if __name__ == '__main__':
    rng = Random(72145)
    totals = [trial(rng, rng.choice([5, 7, 12, 20]), 10, rng.randrange(3))
              for _ in range(1000)]
    print(len(totals), 'instances,', sum(a for a, _ in totals), 'pivots,',
          sum(b for _, b in totals), 'window rows outside global exceptions')
