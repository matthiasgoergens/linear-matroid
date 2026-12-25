"""Decode blocks using only public stamps, trigger headers and sparse degrees."""
from collections import Counter
from itertools import permutations
from random import Random
from check_seal import parts


def decode(B, Y, edges, stamp, header, bad, children, degrees):
    union = set()
    parents = list(degrees.elements())
    for order in permutations(parents):
        trial = set(zip(order, sorted(children)))
        if trial <= edges:
            union |= trial
    active = B | Y
    blocks = []
    for seed, t in header:
        seen = {seed}
        while True:
            new = {x for x,y in edges if y in seen and x in active}
            new |= {y for x,y in edges if x in seen and y in active
                    and ((x,y) in union or (y not in bad and stamp[y] < t))}
            if new <= seen:
                break
            seen |= new
        blocks.append(seen)
        active -= seen
    return blocks, len(union) > len(children)


def experiment(rng):
    B, Y = set(range(7)), set(range(7,14))
    order = rng.sample(range(14),14)
    pos = {x:i for i,x in enumerate(order)}
    p = rng.choice([.15,.35,.65,.95])
    edges = {(x,y) for x in B for y in Y if pos[x] < pos[y] and rng.random() < p}
    a = rng.randrange(1,7)
    active = B.copy()
    blocks, triggers = [], []
    for y in order:
        if y in Y:
            active.add(y)
            U, = [S for S in parts(active,edges)[0] if y in S]
            if len(U) > a:
                blocks.append(U)
                triggers.append(y)
                active -= U
    block = {v:i for i,U in enumerate(blocks+[active]) for v in U}
    anchors = sorted(rng.sample(range(14),rng.randrange(15)))
    times = [sum(j <= pos[t] for j in anchors) for t in triggers]
    header = list(zip(triggers,times))
    bad, stamp = set(), {}
    mode = rng.random()
    for y in Y:
        i = block[y]
        target = max((times[block[x]] for x,z in edges if z == y and block[x] < i),default=0)
        actual = sum(j < pos[y] for j in anchors)
        assert target <= actual
        if rng.random() < mode or (y not in active and pos[y] not in anchors and actual == times[i]):
            bad.add(y)
            stamp[y] = rng.randint(0,actual)
        else:
            stamp[y] = rng.randint(target,actual)
    children, degrees = set(), Counter()
    for root,U in zip(triggers,blocks):
        reached = {root}
        while reached != U:
            x,y = rng.choice(sorted((x,y) for x,y in edges if x in U and y in U
                                   and ((x in reached) != (y in reached))))
            if x in reached and y in bad:
                degrees[x] += 1
                children.add(y)
            reached |= {x,y}
    result,multiple = decode(B,Y,edges,stamp,header,bad,children,degrees)
    assert result == blocks
    return multiple, not anchors, len(times) != len(set(times)), len(blocks) >= 2


if __name__ == '__main__':
    rng = Random(98977)
    trials = [experiment(rng) for _ in range(12000)]
    print(len(trials), 'graphs; multiple, empty, ties, multi-block:', *map(sum, zip(*trials)))
