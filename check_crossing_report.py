"""Full batch replays for the endpoint-degree certificate.

Random schedules obey the slot constraints. They are not assumed to
be posterior quantiles. The test never gives the decoder the blocks.
"""
from collections import Counter, deque
from itertools import product
from random import Random
from check_ambiguous_flood import close


def decode(edges, counts, targets, internal, external, history, initial, roots, sources):
    # Enumerate each realisation of these degrees by matching stubs.
    a,b = counts
    possible = set()
    ways = set()
    def extend(left, right, chosen):
        nonlocal ways
        if not left:
            ways.add(tuple(sorted(chosen)))
            possible.update(chosen)
            return
        x = left[0]
        for y in right:
            if right[y] and (x,y) in edges:
                right[y] -= 1
                extend(left[1:], right, chosen+[(x,y)])
                right[y] += 1
    extend(list(a.elements()),b.copy(),[])
    assert ways
    seen = dict(initial)
    predicted, retired = [], {}
    for i,(y,t,answer) in enumerate(history):
        if y in targets:
            reached = {y}
            while True:
                n = len(reached)
                for x,z in possible:
                    if x in reached or z in reached:
                        reached.update((x,z))
                if n==len(reached):
                    break
            direct = any(roots[r]<t for r in roots.keys() & reached)
            inside = any(seen.get(z,10**6)<=t for z in reached & internal)
            outside = any(x in reached and z in external and seen.get(z,10**6)<=t
                          for x,z in edges)
            prior = any(retired.get(z,10**6)<=t for z in reached & sources)
            if direct or inside or outside or prior:
                predicted.append((i,y))
        if answer:
            retired[y] = t
            seen[y] = t-(answer==2)
    return predicted,len(ways)


def trial(rng):
    B,Y = set(range(9)),set(range(9,20))
    seq = rng.sample(sorted(B|Y),20)
    pos = {x:i for i,x in enumerate(seq)}
    edges = {(x,z) for x,z in product(B,Y) if pos[x]<pos[z] and rng.random()<.39}
    groups,roots = close(B,edges,seq,rng.randint(2,6))
    block = {x:i for i,g in enumerate(groups) for x in g}
    anchors = set(rng.sample(seq,8))
    slot = {x:sum(pos[z]<pos[x] for z in anchors) for x in seq}
    date = {r:slot[r]+(r in anchors) for r in roots}
    time = lambda y: date[roots[block[y]]]
    initial = {z:slot[z]+1 for z in anchors}
    hist, end, last = [],{},{}
    queues = {}
    for z in set(seq)-anchors:
        low = [t for t in range(1,slot[z]+1) if rng.random()<.23]
        last[z] = max(low,default=0)
        queues[z] = deque(low+[rng.randint(slot[z]+1,9)])
    while queues:
        y = rng.choice(sorted(queues))
        t = queues[y].popleft()
        reply = (slot[y]<t)+(slot[y]<t-1)
        if reply:
            end[y] = len(hist)
            del queues[y]
        hist.append((y,t,reply))
    D = {y for y in (Y & block.keys())-anchors-set(roots)
         if slot[y]<time(y)<hist[end[y]][1]}
    accepted, crossings, cheaper, many = 0,0,0,0
    earlier = 0
    for mode in ['direct','internal','external','prior']:
        sources = set()
        targets,internal,external = set(),set(),set()
        cert = set()
        red = {i for i in range(len(groups)+1) if rng.random()<.5}
        split = {i:rng.randrange(date[r]+1) for i,r in enumerate(roots)}
        for y in sorted(D):
            j = block[y]
            if mode=='external' and j not in red:
                continue
            t = hist[end[y]][1]
            seen = dict(initial)
            for z,v,r in hist[:end[y]]:
                if r:
                    seen[z] = v-(r==2)
            paths = {y:[]}
            q = deque([y])
            while q:
                v = q.popleft()
                for z in sorted(groups[j]-paths.keys()):
                    e = (z,v) if v in Y else (v,z)
                    if e in edges:
                        paths[z] = paths[v]+[e]
                        q.append(z)
            if mode=='direct':
                path = paths[roots[j]]
            elif mode=='prior':
                good = [z for z in D & paths.keys() if end[z]<end[y] and hist[end[z]][1]<=t]
                if not good:
                    continue
                z = min(good)
                sources.add(z)
                earlier += 1
                path = paths[z]
            elif mode=='internal':
                good = [z for z in paths if z in seen and seen[z]<=t and
                        last[y]<=split[j]<=slot[z]]
                if not good:
                    continue
                z = min(good,key=lambda z:slot[z])
                internal.add(z)
                cheaper += slot[z]<slot[y]
                path = paths[z]
            else:
                good = [(x,z) for x,z in edges if x in paths and
                        block.get(z,len(groups)) not in red and seen.get(z,10**6)<=t]
                if not good:
                    continue
                x,z = min(good)
                external.add(z)
                crossings += 1
                path = paths[x]
            cert.update(path)
            targets.add(y)
        if targets:
            counts = Counter(x for x,z in cert), Counter(z for x,z in cert)
            pred,ways = decode(edges,counts,targets,internal,external,hist,initial,
                               date if mode=='direct' else {}, sources)
            assert pred==sorted((end[y],y) for y in targets)
            accepted += len(targets)
            many += ways>1
    return accepted,crossings,cheaper,many,earlier


if __name__=='__main__':
    rng = Random(423)
    totals = list(map(sum,zip(*(trial(rng) for _ in range(5000)))))
    print('Predictions, crossings, cheaper witnesses, multiple realisations, earlier residuals:',totals)
    assert all(totals)
