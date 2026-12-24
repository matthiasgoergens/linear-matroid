"""Count comparisons explicitly. Check slot updates, gap packing and the matroid lift."""
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def recover(order, advice, b, q, rng):
    rank = {x: i for i, x in enumerate(order)}
    n = len(order)
    arrival = rng.sample(order, n)
    chain = []
    mass = [1] * len(advice)
    calls = 0
    events = []
    factor = 1 << b
    for x in arrival:
        pos = {a: i+1 for i, a in enumerate(chain)}
        w = sum(mass)
        hist = [0] * (len(chain)+1)
        forecast = []
        for weight, proposal in zip(mass, advice):
            if x not in proposal:
                forecast.append(None)
                continue
            j = next((pos[y] for y in reversed(proposal[:proposal.index(x)]) if y in pos), 0)
            hist[j] += weight
            forecast.append(j)
        marks = [0]
        gap = 0
        for j in range(1, len(hist)):
            gap += hist[j]
            if factor * gap > w:
                marks.append(j)
                gap = 0
        assert len(marks) <= factor+1

        def passed(j):
            nonlocal calls
            if j > len(chain):
                return False
            calls += 1
            return rank[chain[j-1]] < rank[x]

        lo, hi = 0, len(marks)
        while hi > lo+1:
            mid = (hi+lo)//2
            if passed(marks[mid]):
                lo = mid
            else:
                hi = mid
        m = marks[lo]
        u = marks[hi] if hi < len(marks) else len(hist)
        for a, j in enumerate(forecast):
            if j is not None and m < j < u:
                mass[a] *= factor
        assert sum(mass) <= 2*w
        radius = q*q
        while radius < n and rng.getrandbits(1):
            radius *= 16
        ok = not passed(m+radius+1)
        if ok:
            lo, hi = m, min(u, m+radius+1)
            while hi > lo+1:
                mid = (hi+lo)//2
                if passed(mid):
                    lo = mid
                else:
                    hi = mid
            i = lo
            chain.insert(i, x)
        # Audit only. No answers from these checks influence the algorithm.
        actual = sum(rank[y] < rank[x] for y in pos)
        assert m <= actual < u and ok == (actual-m <= radius)
        assert not ok or i == actual
        events.append((x, forecast, m, actual, ok))
    assert chain == sorted(chain, key=rank.get)
    for a, proposal in enumerate(advice):
        if proposal != sorted(proposal, key=rank.get):
            continue
        retained = []
        bad = 0
        for x, forecast, m, i, ok in events:
            if x not in proposal:
                continue
            j = forecast[a]
            assert j <= i
            if j > m:
                bad += 1
            elif ok:
                for y in retained:
                    if rank[y] < rank[x]:
                        assert rank[x]-rank[y] >= i-m
            if ok:
                retained.append(x)
        assert factor**bad <= mass[a] <= len(advice)*2**n
    return chain, calls


def trial(n, rng, is_vamos):
    order = rng.sample(range(n), n)
    cols = [rng.getrandbits(n//2) for _ in order]
    rank = vamos if is_vamos else lambda a: len(greedy(cols, (), a))
    g = scan(rank, set(), order)
    b = {x for x in order if rng.randrange(2)}
    errors = g ^ b
    target = [x for x in order if x in errors]
    menu = [target, [], [x for x in order if x in g]]
    menu.extend(rng.sample(order, rng.randrange(n+1)) for _ in range(12))
    c, calls = recover(order, menu, rng.randint(1, 5), rng.choice([1, 2]), rng)
    forced = b - set(c)
    answer = forced | scan(rank, forced, c)
    assert len(g ^ answer) <= 2*len(errors - set(c))
    return calls, len(order)-len(c)


if __name__ == '__main__':
    rng = Random(274)
    results = [trial(8 if i % 2 else rng.randint(8, 72), rng, i % 2) for i in range(2000)]
    print('2000 instances passed, comparisons and omissions:', *map(sum, zip(*results)))
