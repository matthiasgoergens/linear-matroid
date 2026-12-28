"""Audit the prefix argument. Extrema batches are simulated by direct scans."""
from random import Random


def trial(n, d, a, C, rng):
    key = rng.sample(range(n), n)
    rows = [rng.sample([y for y in range(n) if y != x], n-1) for x in range(n)]
    forecasts = [[rng.randrange(n) for _ in rows] for _ in range(20)]
    sign = [rng.choice([-1, 1]) for _ in rows]
    bad = [[j for j, y in enumerate(row, 1) if sign[x]*(key[y]-key[x]) > 0]
           for x, row in enumerate(rows)]
    truth = [b[d]-1 if len(b) > d else n-1 for b in bad]
    # Include exact forecasts, unknown to the search.
    forecasts.append(truth)
    weights = [1]*len(forecasts)
    cap = [n-1]*n
    losses = [0]*len(weights)
    failures = set()
    D = [1]
    while 2**D[-1] < n:
        D.append(2**D[-1])
    c = (len(D)-1).bit_length()
    for i in reversed(range(len(D))):
        sample = {x for x in range(n) if rng.randrange(D[i]) == 0}
        for x, row in enumerate(rows):
            pos = {y: j for j, y in enumerate(row[:cap[x]], 1) if y in sample}
            val = lambda y: sign[x]*key[y]
            if i == len(D)-1:
                kept = set(pos)
            else:
                buckets = {}
                for y in pos:
                    color = rng.randrange(C * (1 << i) * D[i+1])
                    if color not in buckets or val(y) > val(buckets[color]):
                        buckets[color] = y
                kept = set(buckets.values())
            wrong = sorted(pos[y] for y in pos if val(y) > val(x))
            slim = sorted(pos[y] for y in kept if val(y) > val(x))
            if wrong[:d+1] != slim[:d+1]:
                failures.add(x)
            j = [min(cap[x], f[x]) for f in forecasts]
            total = sum(weights)
            lo, hi = 0, cap[x]+1
            for _ in range(a+c):
                live = sorted((z, w) for z, w in zip(j, weights) if lo < z < hi)
                if not live:
                    break
                half = sum(w for _, w in live)//2
                for mid, w in live:
                    half -= w
                    if half < 0:
                        break
                top = sorted((y for y in kept if pos[y] <= mid), key=val, reverse=True)
                passed = len(top) <= d or val(top[d]) < val(x)
                if x not in failures:
                    assert passed == (sum(z <= mid for z in wrong) <= d)
                if passed:
                    lo = mid
                else:
                    hi = mid
            for r, z in enumerate(j):
                if lo < forecasts[r][x] <= min(truth[x], cap[x]):
                    assert lo < z < hi
                    losses[r] += 1
                if lo < z < hi:
                    weights[r] *= 1 + (1 << a)
            assert (sum(weights)-total)*(1 << c) <= total
            cap[x] = lo
            assert lo <= truth[x] or x in failures or i > 0
    result = [k if k <= t else 0 for k, t in zip(cap, truth)]
    for r, f in enumerate(forecasts):
        misses = sum(k < z <= t for k, z, t in zip(result, f, truth))
        assert misses <= losses[r] + len(failures)
        assert 2**(a*losses[r]) <= weights[r] <= len(weights)*4**n
    return len(failures), sum(losses)


if __name__ == '__main__':
    rng = Random(887)
    totals = [trial(rng.randrange(3, 85), rng.randrange(5), rng.randrange(1, 6),
                    rng.choice([1, 2, 16, 128]), rng) for _ in range(600)]
    assert all(map(sum, zip(*totals)))
    print('600 trials passed. Rows losing blockers and record losses:', *map(sum, zip(*totals)))
