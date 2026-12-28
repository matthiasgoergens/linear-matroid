"""Winner closure at residual deadlines, with random crossing graphs.

Stress the deterministic decoder with arbitrary legal retirement
thresholds. This needs no assumptions about the posterior law.
"""
from itertools import combinations
from random import Random
from check_ambiguous_flood import close


def case(rng):
    B, Y = set(range(16)), set(range(16, 36))
    order = list(B | Y)
    rng.shuffle(order)
    key = {x:i for i,x in enumerate(order)}
    prob = rng.uniform(.05, .5)
    edges = {(x,y) for x in B for y in Y if key[x]<key[y] and rng.random()<prob}
    adj = {y:{x for x,z in edges if y==z} for y in Y}
    groups, roots = close(B, edges, order, rng.randint(2,9))
    idx = {v:i for i,g in enumerate(groups) for v in g}
    anchors = set(rng.sample(order,rng.randint(1,len(order))))
    slot = {v:sum(key[x]<key[v] for x in anchors) for v in order}
    times = [slot[r]+int(r in anchors) for r in roots]
    known = (Y & idx.keys()) - {y for y in Y & idx.keys()
                               if y not in anchors and slot[y]<times[idx[y]]}
    # Include all triggers, even unsampled ones.
    known.update(roots)
    height = len(anchors)+1
    u = {y:rng.randint(slot[y]+1,height) for y in Y}
    when = {y:(rng.randint(u[y],height),y) for y in Y}
    ordinary = (Y & idx.keys()) - known
    D = {y for y in ordinary if u[y]>times[idx[y]]}
    A = {y for y in ordinary-D if when[y][0]>times[idx[y]]}

    def grow(seed, candidates, prior):
        found = seed.copy()
        tape = {}
        while True:
            for y in sorted(candidates):
                if found & adj[y] and adj[y]-found-prior:
                    tape[y] = len(adj[y]-found-prior)
                    found.update(adj[y]-prior)
                    break
            else:
                return found, tape

    prior, token, helpers = set(), {}, set()
    for i,g in enumerate(groups):
        deadline = min((when[y] for y in D if idx[y]>=i), default=None)
        if deadline is None:
            break
        missing = sorted(y for y in g & A if when[y]>=deadline)
        avail = (g & Y)-set(missing)
        seed = adj[roots[i]]-prior
        for k in range(len(missing)+1):
            for subset in combinations(missing,k):
                reached, tape = grow(seed, avail | set(subset), prior)
                if reached==g & B:
                    break
            if reached==g & B:
                break
        assert reached==g & B
        helpers.update(subset)
        for y in (D | set(subset)) & g:
            token[y] = tape.get(y,0)
        prior |= reached
    assert set(token)==D | helpers and sum(token.values())<=len(B)
    reported, predicted = {}, set()
    for y in sorted(Y,key=when.get):
        if y in token:
            prior = set()
            for i,r in enumerate(roots):
                if times[i]>=u[y]:
                    break
                found = adj[r]-prior
                while True:
                    before = len(found)
                    for z in sorted(Y):
                        if not adj[z] & found:
                            continue
                        if z in token:
                            ok = len(adj[z]-prior-found)<=token[z]
                        elif z in known:
                            ok = idx[z]==i
                        else:
                            ok = reported.get(z,height+1)<=times[i]
                        if ok:
                            found |= adj[z]-prior
                    assert found <= groups[i] & B
                    if before==len(found):
                        break
                if len(found)!=len(groups[i] & B):
                    break
                prior |= found
                if adj[y]<=prior:
                    predicted.add(y)
                    break
        reported[y] = u[y]
    assert D==predicted
    return len(D),len(A),len(helpers)


if __name__=='__main__':
    rng = Random(712)
    counts = list(map(sum,zip(*(case(rng) for _ in range(5000)))))
    print('Residual, recovered, paid:', counts)
    assert 0 < counts[2] < counts[1]
