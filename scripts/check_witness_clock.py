"""Check clock predictions on a sparse subset of each hidden graph."""
from random import Random
from collections import deque
from check_ambiguous_flood import close


def fire(adj, W, token, seed):
    reached = seed & W
    while True:
        old = len(reached)
        for z,k in token.items():
            if len((adj[z] & W)-reached)<=k:
                reached |= adj[z] & W
        if len(reached)==old:
            return reached


def trial(rng):
    B, Y = set(range(20)), set(range(20,42))
    order = list(B | Y)
    rng.shuffle(order)
    key = {x:i for i,x in enumerate(order)}
    prob = rng.uniform(.04,.38)
    edges = {(x,y) for x in B for y in Y if key[x]<key[y] and rng.random()<prob}
    adj = {y:{x for x,z in edges if y==z} for y in Y}
    groups, roots = close(B,edges,order,rng.randint(3,10))
    idx = {v:i for i,g in enumerate(groups) for v in g}
    anchors = set(rng.sample(order,rng.randint(1,len(order))))
    slot = {v:sum(key[x]<key[v] for x in anchors) for v in order}
    times = [slot[r]+int(r in anchors) for r in roots]
    height = len(anchors)+1
    u = {y:rng.randint(slot[y]+1,height) for y in Y}
    when = {y:(rng.randint(u[y],height),y) for y in Y}
    D = {y for y in Y & idx.keys() if y not in anchors and y not in roots
         and slot[y]<times[idx[y]]<u[y]}
    targets = {y for y in D if rng.random()<.75}
    W,token = set(),{}
    for i,g in enumerate(groups):
        # A BFS path to each target. No other winners are retained.
        parent = {roots[i]:None}
        q = deque(parent)
        while q:
            v = q.popleft()
            for z in sorted(g):
                if z not in parent and ((z,v) in edges or (v,z) in edges):
                    parent[z] = v
                    q.append(z)
        selected = set()
        for y in targets & g:
            while y is not None:
                selected.add(y)
                y = parent[y]
        W |= selected & B
        covered = adj[roots[i]] & W & g
        for z in parent:
            if z in selected & Y and z!=roots[i]:
                here = adj[z] & W & g
                assert here & covered
                token[z] = len(here-covered)
                covered |= here
        assert covered==W & g
    assert sum(token.values())<=len(W)
    assert len(token)<=len(W)+len(targets)
    earlier = set()
    for y in sorted(token,key=when.get):
        # Check every possible smaller probe threshold, including
        # nonretiring batches with all available earlier reports.
        for t in range(1,u[y]+1):
            seed = set()
            for i,r in enumerate(roots):
                if times[i]<t:
                    seed |= adj[r]
            for z in earlier:
                if u[z]<=t:
                    seed |= adj[z]
            known = fire(adj,W,token,seed)
            assert all(times[idx[x]]<t for x in known)
            if len((adj[y]&W)-known)<=token[y]:
                assert times[idx[y]]<t
                if y in D:
                    assert slot[y]<t-1
            elif y in targets and t==u[y]:
                raise AssertionError('missed residual')
        if y in D:
            earlier.add(y)
    return len(targets),len(W),len(token),sum(token.values())


def crossing():
    # A witness from date 2 is next to a trigger at date 4 and a
    # previously retired residual from date 3 with threshold 4.
    # At query 4 only the residual works. At 5 either works.
    adj = {'target':{0}, 'earlier':{0,1}, 'trigger':{0,2}}
    W,token = {0},{'target':0}
    for t in range(2,6):
        for past in [True,False]:
            seed = set()
            if 4<t:
                seed |= adj['trigger']
            if past and 4<=t:
                seed |= adj['earlier']
            assert bool(fire(adj,W,token,seed))==(4<t or (past and 4<=t))


if __name__=='__main__':
    crossing()
    rng = Random(91)
    print('Targets, winners, marks, sum k:',
          list(map(sum,zip(*(trial(rng) for _ in range(2500))))))
