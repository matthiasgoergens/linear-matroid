"""Exact compressed simulation on direct sums of uniform components.

All outside chains have strictly increasing release dates. Each component
has as many private rows as outside labels, and all rows follow the clock.
The forecast is the cover. See SHORE_VARIATION.md for why the first
unforced label, and only that label, is exposed in each unfinished chain.
"""
from collections import Counter


def increments(chains, fixed):
    g = Counter()
    for i, chain in enumerate(chains):
        # A deadline forces its entire remaining prefix. At private row
        # j (zero-based), marginal slack is -1 if the quota is already full.
        first = 0
        for j in sorted(fixed[i]):
            g[chain[j]] += j+1-first
            first = j+1
        for j in range(len(chain)-first, len(chain)):
            g[i, j] = -1
    assert sum(g.values()) == 0
    return g


def simulate(t, selective):
    k = t*t
    chains = [list(range(2,k+t+2))]
    for i in range(1,t+1):
        chains.append(list(range(2,i+1)) + [k+t+2-i])
    fixed = [set() for _ in chains]
    old = Counter()
    cost = 0
    for step in range(1,t+1):
        nexts = []
        for j, chain in enumerate(chains):
            p = next((a for a in range(len(chain)) if a not in fixed[j]), None)
            if p is not None:
                nexts.append((j, p))
        dates = {chains[j][p] for j,p in nexts}
        assert dates == {step+1,k+t+2-step}
        if selective:
            for j,p in nexts:
                fixed[j].add(p)
        else:
            for j,chain in enumerate(chains):
                fixed[j].update(i for i,d in enumerate(chain) if d in dates)
        g = increments(chains, fixed)
        change = sum(abs(g[j]-old[j]) for j in g.keys() | old.keys())
        if selective:
            assert change == 2*len(nexts)
        else:
            assert g[k+t+2-step] - old[k+t+2-step] >= k-step
        cost += change
        old = g
    m = k+t+1 + sum(map(len,chains))
    return m,cost


if __name__ == '__main__':
    for t in (2,4,8,16,32,64):
        m,old = simulate(t,False)
        _,new = simulate(t,True)
        assert new <= 2*m
        print(f'{t=} {m=} {old=} {new=}')
