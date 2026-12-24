"""Bayesian anchor phase of BUCKET_ADVICE.md, with finite posterior support."""
from collections import Counter
from random import Random


def run(states, actual, b, sample, events):
    # A state gives the true ranks and the labels omitted by the advice.
    rank = states[actual][0]
    posterior = states[:]
    n = len(rank)
    chain, placed, dropped = [], set(), set()
    queried = {}

    def test(x, y):
        nonlocal posterior
        if (x, y) not in queried:
            assert x in sample or y in sample
            less = rank[x] < rank[y]
            posterior = [(r,h) for r,h in posterior if (r[x] < r[y]) == less]
            assert posterior
            queried[x,y], queried[y,x] = less, not less
        return queried[x,y]

    def place(x):
        while True:
            mass = len(posterior)
            for y in [x]+chain[:]:
                if 3*sum(y in h for _,h in posterior) >= mass:
                    dropped.add(y)
                    if y != x:
                        chain.remove(y)
                        events['retired anchor'] += 1
            if x in dropped:
                return
            votes = [sum(r[y] < r[x] for r,_ in posterior) for y in chain]
            i = next((j for j,v in enumerate(votes) if 4*v <= 3*mass), len(chain))
            if i < len(chain) and 4*votes[i] >= mass:
                assert (x,chain[i]) not in queried
                test(x, chain[i])
                events['balanced'] += 1
                continue
            if (i and not test(chain[i-1],x)) or (i < len(chain) and not test(x,chain[i])):
                events['failed slot'] += 1
                continue
            if x in sample:
                chain.insert(i,x)
            else:
                placed.add(x)
            return

    for x in sorted(sample):
        place(x)
    for x in sorted(set(range(n))-sample):
        place(x)
    assert chain == sorted(chain, key=rank.__getitem__)
    # Infer the final gap from the surviving comparisons. Earlier bracket
    # endpoints may have been retired, so retain them in the comparison DAG.
    reach = {(i,j) for (i,j),v in queried.items() if v}
    for k in range(n):
        reach |= {(i,j) for i,x in reach if x == k for y,j in reach if y == k}
    gaps = [[] for _ in range(len(chain)+1)]
    for x in set(range(n))-set(chain):
        if x in placed:
            assert all((x,y) in reach or (y,x) in reach for y in chain)
            gaps[sum((y,x) in reach for y in chain)].append(x)
    out = []
    for i,g in enumerate(gaps):
        def crowded(r):
            lo = r[chain[i-1]] if i else -1
            hi = r[chain[i]] if i < len(chain) else n
            hits = sum(lo < r[y] < hi for y in sample)
            return hi-lo-1 <= 4*b*hits
        if 16*sum(crowded(r) for r,_ in posterior) >= 15*len(posterior):
            dropped.update(g)
        else:
            # Reference sort substitutes for repeated selection.
            g = sorted(set(g)-dropped, key=rank.__getitem__)
            out.extend(g[j:j+b] for j in range(0,len(g),b))
        if i < len(chain):
            out.append([chain[i]])
    assert all(0 < len(a) <= b for a in out)
    assert [x for a in out for x in a] == sorted(set(range(n))-dropped, key=rank.__getitem__)
    return len(dropped)


if __name__ == '__main__':
    rng = Random(445)
    events = Counter()
    for i in range(120):
        n, b = 14, rng.choice([1,2,3,5,9])
        states = []
        for _ in range(40):
            r = rng.sample(range(n),n)
            # Advice consists of the actual buckets off this deletion set.
            h = set(rng.sample(range(n), rng.randrange(4)))
            states.append((r,h))
        sample = {x for x in range(n) if rng.randrange(b) == 0}
        loss = sum(run(states,j,b,sample,events) for j in range(len(states)))
        assert loss <= sum(3*len(h)+13*b*len(sample & h) for _,h in states)
    assert min(events.values()) > 0
    print('4800 posterior runs', dict(events))
