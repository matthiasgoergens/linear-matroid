"""Exact small tests. The exponential work uses unweighted ranks only."""
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, order, reveal, pivots):
    n = len(order)
    sets = [{x for x in order if m >> x & 1} for m in range(1 << n)]
    ranks = {frozenset(s): rank(s) for s in sets}
    total = sum(ranks.values())
    prefixes = [set(order[:order.index(x)]) for x in pivots]
    # Pivots arrive first in an arbitrary order. Only earlier pivots
    # can be queried while placing each new pivot.
    reveal = [x for x in reveal if x in pivots]+[x for x in reveal if x not in pivots]
    known = []
    used = 0
    # Maintain only previous answers for prediction.
    past = [set() for _ in pivots]
    errors = [0]*len(pivots)
    bills = [0]*len(pivots)
    buckets = [set() for _ in range(len(pivots)+1)]
    probes = 0
    for i, x in enumerate(reveal):
        future = set(reveal[i+1:])
        subsets = [s for s in sets if s <= future]
        q = [sum(ranks[frozenset(a|s|{x})]-ranks[frozenset(a|s)]
                 for s in subsets) for a in past]
        assert q == sorted(q, reverse=True)
        forecast = sum(2*t > len(subsets) for t in q)
        indices = [pivots.index(y) for y in known]
        pos = sum(h < forecast for h in indices)
        # Only q for known pivots is needed. The other q's audit the proof.
        while pos and order.index(x) < order.index(known[pos-1]):
            used += 1
            pos -= 1
        while pos < len(known) and order.index(known[pos]) < order.index(x):
            used += 1
            pos += 1
        if x in pivots:
            known.insert(pos,x)
            assert known == sorted(known, key=order.index)
        else:
            assert known == pivots
        j = forecast
        while j and x != pivots[j-1] and order.index(x) < order.index(pivots[j-1]):
            j -= 1
            probes += 1
        while j < len(pivots) and order.index(pivots[j]) <= order.index(x):
            j += 1
            probes += 1
        buckets[j].add(x)
        for h, a in enumerate(past):
            yes = j <= h
            assert yes == (x in prefixes[h])
            if yes:
                a.add(x)
            errors[h] += yes != (forecast <= h)
            bills[h] += (q[h] if yes else len(subsets)-q[h]) << i
    assert used <= probes == sum(errors)
    for a, e, b in zip(prefixes, errors, bills):
        assert 2*(b+total) == (2*rank(a)+n-len(a)) << n
        assert e << n <= 4*b
    earlier = set()
    result = set()
    for bucket in buckets:
        result |= scan(rank, earlier, [x for x in order if x in bucket])
        earlier |= bucket
    assert result == scan(rank, set(), order)
    return len(pivots), probes


if __name__ == '__main__':
    rng = Random(902)
    cuts = steps = 0
    for i in range(600):
        n = 8
        rank = vamos if i%2 else binary([rng.randrange(16) for _ in range(n)])
        order = rng.sample(range(n), n)
        reveal = rng.sample(range(n), n)
        pivots = sorted(rng.sample(order, rng.randint(0,n)), key=order.index)
        c, s = check(rank, order, reveal, pivots)
        cuts += c
        steps += s
    print('600 instances,', cuts, 'cuts,', steps, 'slot moves')
