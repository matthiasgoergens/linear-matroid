"""Exact sampled-count check for private quotas with public polymatroid slots."""
from collections import Counter
from itertools import product
from random import Random

rng = Random(7319)
stats = Counter()


def check():
    n = rng.randrange(3, 10)
    h = rng.randrange(1, 6)
    states = range(1 << h)
    groups = range(rng.randrange(2, 6))
    group = [rng.choice(groups) for _ in range(n)]
    caps = [rng.randrange(3) for _ in groups]
    elig = [rng.choice(states) for _ in range(n)]
    rows = [rng.choice(states) for _ in range(n)]
    g = [sum(bool(a & z) for a in rows) for z in states]
    # Fixed local choices plus eligibility outside z.
    table = []
    for t in range(n+1):
        def local(b, z):
            here = [i for i in range(t) if group[i] == b]
            return min(len(here), caps[b]+sum(bool(elig[i] & ~z) for i in here))
        table.append([[local(b, z) for b in groups] for z in states])

    def solve(sample, q, domain=states):
        chain, gains = [0], []
        old = 0
        for prefix in table[1:]:
            vals = [g[z]+q*sum(prefix[z][b] for b in sample) for z in states]
            r = min(vals[j] for j in domain)
            gains.append(r-old)
            old = r
            z = max(j for j in domain if vals[j] == r)
            assert z | chain[-1] == z
            if z != chain[-1]:
                chain.append(z)
        return chain, gains

    chain, winners = solve(groups, 1)
    win = [i for i in range(n) if winners[i]]
    for slots in product(*[[0]+[1 << j for j in range(h) if elig[i] >> j & 1]
                           for i in win]):
        if any(sum(group[i] == b and not a for i, a in zip(win, slots)) > caps[b]
               for b in groups):
            continue
        if all(sum(bool(a & z) for a in slots) <= g[z] for z in states):
            break
    else:
        raise AssertionError('no feasible assignment')
    slots = [a & chain[-1] for a in slots]
    assert sum(bool(a) for a in slots) == g[chain[-1]]
    for mask in range(1 << len(groups)):
        sample = [b for b in groups if mask >> b & 1]
        for q in (2, 3, 5):
            _, gains = solve(sample, q, [j for j in states if not j & ~chain[-1]])
            cost = sum(abs(gains[i]-q*winners[i]) for i in range(n)
                       if group[i] in sample)
            demand = [a for i, a in zip(win, slots) if group[i] in sample and a]
            loss = 0
            for t, u in zip(chain, chain[1:]):
                loss += max(q*sum(bool(a & z) for a in demand)-g[t | z]+g[t]
                            for z in states if not z & ~(u ^ t))
            bound = 2*loss + g[chain[-1]] - q*len(demand)
            assert cost <= bound
            stats['samples'] += 1
            stats['positive equality'] += cost == bound and cost > 0
            stats['positive slack'] += cost < bound
    stats['instances'] += 1


if __name__ == '__main__':
    for _ in range(150):
        check()
    print(stats)
