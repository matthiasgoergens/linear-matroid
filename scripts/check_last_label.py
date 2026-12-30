"""Exact tails for rematching, plus the shared quantile scan on small matroids."""
from itertools import combinations_with_replacement
from math import comb, ceil, log
from random import Random
from check_split_sample import subsets
from check_batch_repair import vamos
from check_boundary import greedy


def tails():
    cases = 0
    for edges in combinations_with_replacement(range(1,16),4):
        unions = [0]
        for e in edges:
            unions += [u|e for u in unions]
        def zero(s):
            return all(j.bit_count() <= (u & ~s).bit_count()
                       for j,u in enumerate(unions))
        rounds = max(e.bit_count() for e in edges)-1
        den = 1<<rounds
        # For fair coins each label occurs with probability 1-1/den.
        counts = [0]*5
        for s in range(16):
            if zero(s):
                v = sum(not zero(s | (1<<i)) for i in range(4))
                counts[v] += (den-1)**s.bit_count()
        for h in range(1,5):
            assert sum(counts[:h]) <= sum(comb(4,j)*(den-1)**(4-j) for j in range(h))
            cases += 1
    return cases


def menu(n,rank,rng):
    E = frozenset(range(n))
    sets = list(subsets(E))
    r = {s:rank(set(s)) for s in sets}
    order = rng.sample(range(n),n)

    def score(X,S,seq):
        W = X-S
        z = r[X]-r[W]
        for x in seq:
            if x in S and r[W|{x}]>r[W]:
                W = W|{x}
                z -= x in X
        return z

    proposals = rng.sample(sets,24)
    proposals.append(frozenset(order[:n//2]))
    tight = {X for X in proposals if not score(X,E,order)}
    h = log(2*len(proposals))
    probes = 0
    for S in rng.sample(sets,20):
        seq = [x for x in order if x in S]
        live = {X for X in proposals if not score(X,S,seq)}
        thresholds = {}
        for x in E-S:
            for X in live:
                if x in X:
                    bad = [score(X,S|{x},seq[:i]+[x]+seq[i:])>0
                           for i in range(len(seq)+1)]
                    assert bad == sorted(bad)
                    thresholds[X,x] = bad.count(False)
                    probes += 1
        cost = 0
        for _ in range(n):
            x = rng.randrange(n)
            if x in S:
                continue
            start = len(live)
            cut = ceil(start*h/n)
            queue = sorted((X for X in live if x in X),key=lambda X:thresholds[X,x])
            while len(queue)>=cut:
                i = thresholds[queue[cut-1],x]
                if i>len(seq):
                    break
                if i:
                    cost += 1
                    if order.index(x)<order.index(seq[i-1]):
                        break
                live.difference_update(queue[:cut])
                queue = queue[cut:]
            assert tight <= live
            assert sum(bool(score(X,S|{x},order)) for X in queue)<cut
        assert cost<=2*n
    return probes


if __name__ == '__main__':
    rng = Random(3691)
    total = menu(8,vamos,rng)
    for _ in range(40):
        cols = [rng.randrange(16) for _ in range(7)]
        total += menu(7,lambda s:len(greedy(cols,(),s)),rng)
    print(tails(),'tail inequalities,',total,'thresholds checked')
