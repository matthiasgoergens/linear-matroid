"""Test the interval decoder and its single-outsider obstruction."""
from random import Random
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


def walk(B, Y, edges, header, slots, exceptions, tokens, truth=None):
    active = B | Y
    out, counts = [], {}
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
                    if truth is not None:
                        yes = y in truth[i]
                        if yes:
                            tokens[y] = counts[y]
                    else:
                        yes = tokens.get(y, 0) == counts[y]
                else:
                    yes = hi < t
                if yes:
                    seen.add(y)
            if len(seen) == old:
                break
        active -= seen
        out.append(seen)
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
    for y in counts:
        i = block.get(y,len(groups))
        last = max((times[block[x]] for x,z in edges if z == y and block.get(x,i)<i),default=0)
        lo, hi = slots[y]
        assert lo < last <= hi or (i < len(groups) and lo < times[i] <= hi)
    return len(counts), sum(v>1 for v in counts.values())


def obstruction(h):
    cap = h+1
    B = set(range(h+h*cap))
    y = len(B)
    roots = list(range(y+1,y+1+h))
    Y = set(roots) | {y}
    edges = {(x,y) for x in range(h)} | {(x,t) for x,t in enumerate(roots)}
    edges |= {(h+i*cap+j,t) for i,t in enumerate(roots) for j in range(cap)}
    header = list(zip(roots,range(1,h+1)))
    slots = {t:(i,i) for i,t in enumerate(roots)} | {y:(0,h)}
    for i in range(h):
        order = sorted(B)+roots[:i]+[y]+roots[i:]
        groups, actual = close(B, edges, order, cap)
        assert actual == roots and y in groups[i]
        assert walk(B,Y,edges,header,slots,{}, {y:i+1})[0] == groups


if __name__ == '__main__':
    rng = Random(20397)
    cases = [random_case(rng) for _ in range(10000)]
    print('cases, ambiguous, repeated:', len(cases), *map(sum,zip(*cases)))
    for h in range(2,17):
        obstruction(h)
    print('all positions for h = 2 through 16 passed')
