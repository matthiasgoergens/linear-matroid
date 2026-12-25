"""Test the interval decoder and its single-outsider obstruction."""
from random import Random
from itertools import product
from check_seal import parts


def close(B, edges, order, cap):
    active = set(B)
    groups, roots = [], []
    for y in order:
        if y in B:
            continue
        active.add(y)
        U, = [S for S in parts(active, edges)[0] if y in S]
        if len(U) > cap:
            groups.append(U)
            roots.append(y)
            active -= U
    return groups, roots


def walk(B, Y, edges, header, slots, exceptions, tokens, truth=None, reverse=False):
    active = B | Y
    out, counts, previous = [], {}, {}
    claimed = 0
    for i, (root, t) in enumerate(header):
        seen, asked = {root}, set()
        while True:
            old = len(seen)
            seen.update({x for x,y in edges if x in active and y in seen})
            for y in sorted({y for x,y in edges if x in seen and y in active} - seen - asked):
                asked.add(y)
                lo, hi = slots[y]
                if y in exceptions:
                    yes = exceptions[y] == i
                elif lo < t <= hi:
                    counts[y] = counts.get(y, 0) + 1
                    unseen = {x for x,z in edges if z == y and x in active-seen}
                    assert len(unseen) < previous.get(y, len(B)+1)
                    previous[y] = len(unseen)
                    key = len(unseen)+1 if reverse else counts[y]
                    if truth is not None:
                        yes = y in truth[i]
                        if yes:
                            tokens[y] = key
                    else:
                        yes = tokens.get(y, 0) == key
                    if yes:
                        claimed += len(unseen)
                else:
                    yes = hi < t
                if yes:
                    seen.add(y)
                    seen.update({x for x,z in edges if z == y and x in active})
            if len(seen) == old:
                break
        active -= seen
        out.append(seen)
    assert claimed <= len(B)
    return out, counts


def random_case(rng):
    B, Y = set(range(10)), set(range(10,20))
    order = rng.sample(range(20),20)
    pos = {x:i for i,x in enumerate(order)}
    p = rng.uniform(.1,.9)
    edges = {(x,y) for x in B for y in Y if pos[x] < pos[y] and rng.random() < p}
    groups, roots = close(B, edges, order, rng.randrange(1,9))
    anchors = set(rng.sample(order,rng.randrange(21)))
    rank = {v:sum(pos[x] < pos[v] for x in anchors) for v in order}
    times = [rank[v]+int(v in anchors) for v in roots]
    header = list(zip(roots,times))
    block = {v:i for i,U in enumerate(groups) for v in U}
    exceptions = {y:block[y] for y in Y if y in block and rank[y] >= times[block[y]]}
    slots = {y:(rank[y],rank[y]) if y in anchors else
             (rng.randint(0,rank[y]),rng.randint(rank[y],len(anchors))) for y in Y}
    tokens = {}
    assert walk(B,Y,edges,header,slots,exceptions,tokens,groups)[0] == groups
    result, counts = walk(B,Y,edges,header,slots,exceptions,tokens)
    assert result == groups
    reverse_tokens = {}
    assert walk(B,Y,edges,header,slots,exceptions,reverse_tokens,groups,True)[0] == groups
    assert walk(B,Y,edges,header,slots,exceptions,reverse_tokens,reverse=True) == (groups,counts)
    assert sum(k-1 for k in reverse_tokens.values()) <= len(B)
    for y in counts:
        i = block.get(y,len(groups))
        last = max((times[block[x]] for x,z in edges if z == y and block.get(x,i)<i),default=0)
        lo, hi = slots[y]
        assert lo < last <= hi or (i < len(groups) and lo < times[i] <= hi)
    return len(counts), sum(v>1 for v in counts.values())


def obstruction(h, copies=1):
    cap = h+1
    base = copies*h
    B = set(range(base+h*cap))
    extra = list(range(len(B),len(B)+copies))
    roots = list(range(len(B)+copies,len(B)+copies+h))
    Y = set(roots+extra)
    edges = {(r*h+x,y) for r,y in enumerate(extra) for x in range(h)}
    edges |= {(r*h+x,t) for x,t in enumerate(roots) for r in range(copies)}
    edges |= {(base+i*cap+j,t) for i,t in enumerate(roots) for j in range(cap)}
    header = list(zip(roots,range(1,h+1)))
    slots = {t:(i,i) for i,t in enumerate(roots)} | {y:(0,h) for y in extra}
    for indices in product(range(h),repeat=copies):
        order = sorted(B)
        for j,t in enumerate(roots):
            order.extend(y for y,i in zip(extra,indices) if i == j)
            order.append(t)
        groups, actual = close(B, edges, order, cap)
        assert actual == roots and all(y in groups[i] for y,i in zip(extra,indices))
        forward = {y:i+1 for y,i in zip(extra,indices)}
        backward = {y:h-i for y,i in zip(extra,indices)}
        assert walk(B,Y,edges,header,slots,{},forward)[0] == groups
        assert walk(B,Y,edges,header,slots,{},backward,reverse=True)[0] == groups


if __name__ == '__main__':
    rng = Random(20397)
    cases = [random_case(rng) for _ in range(10000)]
    print('cases, ambiguous, repeated:', len(cases), *map(sum,zip(*cases)))
    for h in range(2,17):
        obstruction(h)
    print('all positions for h = 2 through 16 passed')
    obstruction(4,4)
    print('all 256 joint assignments for h = 4 and four copies passed')
