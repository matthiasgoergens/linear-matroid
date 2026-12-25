"""Exhaust the orders of one small split. Use exact rational reply laws."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from check_flood import decode
from check_seal import parts

# An alternating cycle. Restrict to topological orders so all arcs
# point from a winner to a dearer outsider. Two sampled outsiders and a
# sampled winner. The input prior deliberately has dependent slot replies.
B, Y = set(range(4)), set(range(4, 8))
edges = {(0,4),(1,4),(1,5),(2,5),(2,6),(3,6),(0,7),(3,7)}
sample = {0,4,6}
rows = sorted((B | Y) - sample)


def witness(order, anchors, bins, reply, groups):
    active = B.copy()
    closed, header = [], []
    pos = order.index
    slot = lambda v: sum(pos(x) < pos(v) for x in anchors)
    for y in order:
        if y in B:
            continue
        active.add(y)
        S, = [S for S in parts(active, edges)[0] if y in S]
        if len(S) > 2:
            closed.append(S)
            header.append((y,slot(y)+int(y in sample)))
            active -= S

    def forecasts(blocks):
        idx = {v:i for i,S in enumerate(blocks) for v in S}
        times = [t for _,t in header] + [0]
        k = len(blocks)
        return {v: times[idx.get(v,k)] if v in B else
                max((times[idx[x]] for x,y in edges if y == v
                     and idx.get(x,k) < idx.get(v,k)),default=0) for v in rows}

    wanted = forecasts(closed)
    U = {x for x,t in wanted.items() if t and bins[x][t-1] == bins[x][t] == reply[x]}
    hits = [G for G in groups if G & U]
    Z = set().union(*hits)
    reps = {min(G & U) for G in hits}
    bad = Z | {v for S,(_,t) in zip(closed,header) for v in S if slot(v) >= t}
    kids, deg = set(), Counter()
    for S,(y,_) in zip(closed,header):
        seen = {y}
        while S != seen:
            x,z = min((x,z) for x,z in edges if {x,z} <= S and
                      ((x in seen) != (z in seen)))
            if x in seen and z in bad:
                kids.add(z)
                deg[x] += 1
            seen |= {x,z}
    kept = {x:b for x,b in reply.items() if x not in Z}
    stamps = {x:bins[x].index(b) for x,b in kept.items()}
    stamps.update({x:i for i,x in enumerate(anchors)})
    blocks,_ = decode(B,Y,edges,stamps,header,bad,kids,deg)
    assert blocks == closed
    restored = forecasts(blocks)
    assert all(bins[x][restored[x]] == reply[x] for x in reps)
    message = (tuple(header),frozenset(reps),frozenset(Z),frozenset(bad),frozenset(kids),tuple(sorted(deg.items())))
    return reps, Z, message


def test(g):
    by_sample = defaultdict(list)
    for o in permutations(range(8)):
        if all(o.index(x) < o.index(y) for x,y in edges):
            by_sample[tuple(x for x in o if x in sample)].append(o)
    totals = Counter()
    for anchors,orders in by_sample.items():
        slots = [{v:sum(o.index(x) < o.index(v) for x in anchors) for v in rows}
                 for o in orders]
        bins = {}
        for v in rows:
            freq = Counter(s[v] for s in slots)
            labels, mass = [0], freq[0]
            for j in range(1,len(sample)+1):
                cut = 2*(mass+freq[j]) > len(orders)
                labels.append(labels[-1]+cut)
                mass = freq[j] if cut else mass+freq[j]
            bins[v] = labels
        answers = [{v:bins[v][s[v]] for v in rows} for s in slots]
        groups = [set(rows[i:i+g]) for i in range(0,len(rows),g)]
        code = defaultdict(dict)
        weights = defaultdict(dict)
        for o,X in zip(orders,answers):
            U, Z, msg = witness(o,anchors,bins,X,groups)
            # For the selected U, marginalise over ALL orders with the same
            # retained coordinates, irrespective of the masks on those orders.
            joint = sum(all(Y[v] == X[v] for v in rows if v not in Z-U) for Y in answers)
            rest = sum(all(Y[v] == X[v] for v in rows if v not in Z) for Y in answers)
            prod = Fraction(1)
            for v in U:
                q = Fraction(sum(Y[v] == X[v] for Y in answers),len(orders))
                assert 2*q <= 1
                prod *= q
            partial = tuple(X[v] for v in rows if v not in Z)
            recovered = tuple(X[v] for v in sorted(U))
            assert code[msg].setdefault(partial,(recovered,rest)) == (recovered,rest)
            full = sum(Y == X for Y in answers)
            weights[msg][tuple(X.items())] = Fraction(rest,len(orders))*Fraction(full,joint)
            if Z != U:
                totals['deferred'] += 1
            assert prod * 2**len(U) <= 1
            totals['orders'] += 1
            totals['erased'] += len(U)
            totals['positive leakage'] += joint > rest*prod
            totals['multiple'] += len(U) > 1
        assert all(sum(w.values()) <= 1 for w in weights.values())
        for decoded in code.values():
            assert sum(rest for _,rest in decoded.values()) <= len(orders)
    assert min(totals.values()) > 0
    print(totals)


if __name__ == '__main__':
    test(1)
    test(2)
