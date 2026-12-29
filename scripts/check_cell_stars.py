"""Compare reduced basis certificates and early-order tests with full greedy."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

from check_drop_merge import bits, greedy, subsets
from check_future_trees import rank
from check_shore_layers import square_cover


def check_split(pred, z, core, b, orders, f, stats):
    """Reveal only the partition of inverted core pairs."""
    keys = list(pred)
    pairs = [(s,t) for t in bits(core & ~b) for s in bits(z[t] & b & core)]
    cones = {}
    for a in bits(core):
        if a & b:
            cones[a] = a | (pred[a] & b & ~core)
        else:
            cones[a] = a | sum(x for x in keys if not x & (b | core) and pred[x] & a)

    def merge(part, mask):
        touched = {part[x] for x in bits(mask)}
        for x in keys:
            if part[x] in touched:
                part[x] = min(touched)

    records = {}
    for pi,ans in orders.items():
        pos = {x:i for i,x in enumerate(pi)}
        part = {x:x for x in keys}
        for s,t in pairs:
            if pos[t] < pos[s]:
                merge(part, s | t)
        # Even with overlapping cones, every active row minimum wins
        # and every active column maximum loses.
        for a in bits(core):
            if a & b:
                t = min((y for x,y in pairs if x == a),key=pos.get,default=a)
                if pos[t] < pos[a]:
                    assert ans & t
                    stats['row minima'] += 1
            else:
                s = max((x for x,y in pairs if y == a),key=pos.get,default=a)
                if pos[a] < pos[s]:
                    assert not ans & s
                    stats['column maxima'] += 1
        signature = tuple(part.values())
        blocks = part.copy()
        for a in bits(core):
            if signature.count(part[a]) > 1:
                merge(blocks, cones[a])
        records[pi] = signature,blocks
        stats['cone joins'] += any(blocks[x] != part[x] for x in keys if not x & core)
        stats['active components'] += len({p for p in signature if signature.count(p)>1})
        for y in bits(sum(keys) ^ b):
            for x in bits(b):
                if pos[y] < pos[x] and f[(b ^ x) | y] == f[b]:
                    assert blocks[x] == blocks[y]
        for d in set(blocks.values()):
            block = tuple(x for x in pi if blocks[x] == d)
            frozen = b & ~sum(block)
            for x in block:
                assert (f[frozen | x] > f[frozen]) == bool(ans & x)
                frozen |= x
        stats['split tests'] += 1
    for pi,(sig,part) in records.items():
        for i in range(len(pi)-1):
            x,y = pi[i:i+2]
            other = pi[:i]+(y,x)+pi[i+2:]
            if other in records and records[other][0] == sig and orders[pi] != orders[other]:
                assert part[x] == part[y]
                stats['residual swaps'] += 1


def check(rng, n, binary, stats):
    full = (1 << n)-1
    keys = list(bits(full))
    pred = {}
    for x in keys:
        pred[x] = 0
        for y in bits(x-1):
            if rng.randrange(4) == 0:
                pred[x] |= pred[y] | y
    cap = rng.randrange(1,n)
    cols = {x:rng.randrange(16) for x in keys}
    f = {s:rank(cols[x] for x in bits(s)) if binary else min(cap,s.bit_count())
         for s in subsets(full)}
    ideals = {s:r for s,r in f.items() if all(not pred[x] & ~s for x in bits(s))}
    w = min((s for s in subsets(full) if square_cover(ideals,full ^ s)), key=int.bit_count)
    # Include nonminimum covers to keep large prerequisite sets in W.
    if rng.randrange(2):
        w |= rng.randrange(full)
    edges = {x | y for x,y in combinations(keys,2) if not square_cover(ideals,x | y)}
    orders = {}
    early = {}
    for pi in permutations(keys):
        if any(sum(pi[:i]) not in ideals for i in range(n)):
            continue
        ans = sum(x for x,b in greedy(f,pi).items() if b)
        orders[pi] = ans
        q = tuple(x for x in pi if x & w)
        if q not in early:
            pos = {x:i for i,x in enumerate(q)}
            def date(x):
                if x & w:
                    return (pos[x],0)
                return (max((pos[z] for z in bits(pred[x] & w)),default=-1),1)
            early[q] = sum(x for x,b in greedy(f,sorted(keys,key=date)).items() if b)

    for b in set(orders.values()):
        z = pred.copy()
        for y in bits(full ^ b):
            z[y] |= sum(x for x in bits(b) if f[(b ^ x) | y] == f[b])
        for x in keys:
            for y in keys:
                if z[y] & x:
                    z[y] |= z[x]
        assert all(not z[x] & x for x in keys)
        arcs = [(x,y) for y in keys for x in bits(z[y] & ~pred[y])
                if not any(z[t] & x for t in bits(z[y]))]
        adj = {x:[] for x in keys}
        before = {x:0 for x in bits(w)}
        guards = {}
        for x,y in arcs:
            assert b & x and not b & y and x | y in edges
            adj[x].append(y)
            adj[y].append(x)
            if y & w:
                before[y] |= x if x & w else pred[x] & w
            else:
                assert x & w and x not in guards
                guards[x] = pred[y] & w
                stats['empty guard'] += not guards[x]
                stats['multiple choices'] += guards[x].bit_count() > 1
        for x,nb in adj.items():
            assert all(a | d in edges for a,d in combinations(nb,2))
            assert sum(not (a & w) for a in nb) <= 1
        core = w | sum(x for x in keys if adj[x] and not x & w)
        check_split(pred, z, core, b, orders, f, stats)
        for pi,ans in orders.items():
            ok = all(pi.index(x) < pi.index(y) for x,y in arcs)
            assert ok == (ans == b)
            stats['full tests'] += 1
        for q,ans in early.items():
            seen = 0
            ok = True
            for x in reversed(q):
                if x in guards and not seen & guards[x]:
                    ok = False
                if before[x] & seen:
                    ok = False
                seen |= x
            assert ok == (ans == b)
            stats['early tests'] += 1
        stats['candidates'] += 1


if __name__ == '__main__':
    rng = Random(632)
    stats = Counter()
    for i in range(350):
        check(rng, 6, i % 2, stats)
    assert stats['multiple choices'] and stats['empty guard']
    print(dict(stats))
