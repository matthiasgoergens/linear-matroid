"""Test descending probes with explicit individual copies represented by counts.
Simulates prefix safety oracles, including arbitrarily many false positives.
"""
from random import Random


def potential(K, w):
    i = w.bit_length()-1
    return K*i + K*w//(1 << i)


def probe(weights, j, slot, K, B):
    start = sum(weights)
    live = sorted((v, r) for r, v in enumerate(j) if v and weights[r])
    gap = failed = 0
    group = []
    cap = 0
    while live:
        q, r = live.pop()
        if K*(gap + weights[r]) < start:
            group.append(r)
            gap += weights[r]
            continue
        if q <= slot:
            cap = q
            break
        # Remove every tied forecast, including those not yet popped.
        while live and live[-1][0] == q:
            group.append(live.pop()[1])
        group.append(r)
        assert K*sum(weights[s] for s in group) >= start
        for s in group:
            weights[s] = 0
        group, gap = [], 0
        failed += 1
    for r in group:
        if j[r] > cap:
            weights[r] *= B
    end = sum(weights)
    assert K*end + failed*start <= (K+B)*start
    assert potential(K, end) + failed <= potential(K, start) + 2*B
    return cap, failed


def trial(rng):
    m = rng.randrange(1, 31)
    t = rng.randrange(1, 15)
    a = rng.randrange(1, 6)
    B = 1 << a
    K = t*B
    truth = [rng.randrange(101) for _ in range(m)]
    menu = [[rng.randrange(101) for _ in range(m)] for _ in range(rng.randrange(1, 40))]
    # For this audit it suffices to include the correct mask of each row vector.
    # In the algorithm the safe masks are unknown and all are included.
    menu += [[v if v <= x else 0 for v, x in zip(f, truth)] for f in menu]
    menu += [truth, [0]*m]
    weights = [1]*len(menu)
    cap = [100]*m
    failures = 0
    for stage in range(t):
        for i in range(m):
            slot = min(cap[i], rng.randint(truth[i], 100) if stage+1 < t else truth[i])
            j = [min(cap[i], f[i]) for f in menu]
            before = weights.copy()
            cap[i], failed = probe(weights, j, slot, K, B)
            failures += failed
            assert cap[i] <= slot
            for v, u, w in zip(j, before, weights):
                if v <= slot:
                    assert w >= u*(B if v > cap[i] else 1)
    h = (len(menu)-1).bit_length()
    losses = max(sum(k < v <= x for k, v, x in zip(cap, f, truth)) for f in menu)
    assert K*a*losses + failures <= K*(h+1) + 2*B*m*t
    return failures, losses


if __name__ == '__main__':
    rng = Random(888)
    totals = [trial(rng) for _ in range(500)]
    assert all(map(sum, zip(*totals)))
    print("500 trials passed. Failed probes and worst-record losses:", *map(sum, zip(*totals)))
