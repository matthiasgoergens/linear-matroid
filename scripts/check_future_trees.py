"""Exhaustive small-cap audit of the future-tree count and forest code.

The enumerator works entirely with ranks of contractions. The decoder
has only a lifted basis, incidence depths at each label and a preorder
stream of ordered trigger lists. Labels are represented by singleton bits.
"""
from collections import Counter
from terminal_codec import roundtrip
from functools import cache
from itertools import combinations, product
from math import prod


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(full):
    mask = full
    while mask:
        yield mask
        mask = (mask-1) & full


def rank(cols):
    pivots = {}
    for x in cols:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def forest(u, edges):
    """Return components and a maximal acyclic sublist."""
    groups = list(bits(u))
    kept = []
    for x,y in edges:
        if not (x & u and y & u):
            continue
        a = next(v for v in groups if x & v)
        if a & y:
            continue
        b = next(v for v in groups if y & v)
        groups.remove(a)
        groups.remove(b)
        groups.append(a | b)
        kept.append((x,y))
    return tuple(sorted(groups)), kept


def audit(cols, divisor, cutoff, stats):
    E = (1 << len(cols)) - 1
    r = [rank(cols[b.bit_length()-1] for b in bits(s)) for s in range(E+1)]
    stats['inputs'] += 1

    @cache
    def components(c,u):
        # A proper direct-sum cut in (M/c)|u, or a connected ground.
        if not u:
            return ()
        for a in subsets(u):
            if a != u and r[c|a]+r[c|(u^a)] == r[c]+r[c|u]:
                return tuple(sorted(components(c,a)+components(c,u^a)))
        return (u,)

    @cache
    def splits(c,u):
        cap = max(1, u.bit_count()//divisor)
        out = []

        def extend(old, rem, triggers, blocks, kids):
            terminal = components(old,rem)
            if all(a.bit_count() <= cap for a in terminal):
                children = kids + tuple((old,a) for a in terminal)
                out.append((triggers, tuple(sorted(blocks+terminal)),
                            tuple(sorted(children,key=lambda p:p[1]))))
            # Never recurse on a remainder as a new node until the
            # entire ordered list is chosen. The cap stays fixed.
            for a in subsets(rem):
                if a.bit_count() <= cap or components(old,a) != (a,):
                    continue
                for y in bits(a):
                    if r[old|(a^y)] != r[old|a]:
                        continue
                    pieces = components(old,a^y)
                    if all(v.bit_count() <= cap for v in pieces):
                        extend(old|a, rem^a, triggers+(y,), blocks+(a,),
                               kids+tuple((old,v) for v in pieces))

        extend(c,u,(),(),())
        assert out and len(set(out)) == len(out), (cols,c,u,components(c,u),out)
        return out

    @cache
    def count(c,u):
        if u.bit_count() <= cutoff:
            return 1
        return sum(prod(count(*p) for p in kids) for _,_,kids in splits(c,u))

    def trees(c,u):
        # A leaf has ONE tree, with possibly several choices of basis.
        if u.bit_count() <= cutoff:
            bases = [a for a in [0,*subsets(u)]
                     if r[c|a] == r[c|u] == r[c]+a.bit_count()]
            yield (u,(),(u,),()), bases
            return
        for trig,blocks,kids in splits(c,u):
            for plan in product(*(trees(*p) for p in kids)):
                tree = (u,trig,blocks,tuple(t for t,_ in plan))
                lifts = [sum(b) for b in product(*(bs for _,bs in plan))]
                assert all(r[c|a] == r[c|u] == r[c]+a.bit_count() for a in lifts)
                yield tree, lifts

    @cache
    def exchange(basis):
        return tuple((x,y) for x in bits(basis) for y in bits(E^basis)
                     if r[basis^x^y] == r[E])

    def encode(tree, edges, depth, stamps, headers):
        u,trig,blocks,kids = tree
        if kids:
            headers.append(trig)
        sub = [edge for k in kids for edge in encode(k,edges,depth+1,stamps,headers)]
        result = []
        for a in blocks:
            prior = [(x,y) for x,y in sub if a & x and a & y]
            # Mix the tie order to include degree vectors admitting
            # multiple forests. The decoder never uses this tie rule.
            extra = sorted(edges, key=lambda e: (e[0]*3 + e[1]*5) % 17)
            comp, spanning = forest(a,prior+extra)
            assert comp == (a,) and spanning[:len(prior)] == prior
            for x,y in spanning[len(prior):]:
                stamps[x].append(depth)
                stamps[y].append(depth)
            result.extend(spanning)
        return result

    @cache
    def reconstruct(u, edges, degrees):
        # Enumerate every forest realising the degrees, without any
        # block labels or information about which forest was encoded.
        ans = set()
        ways = 0
        for f in combinations(edges,sum(degrees)//2):
            if tuple(sum(x in e for e in f) for x in bits(u)) != degrees:
                continue
            parts, kept = forest(u,f)
            if len(kept) == len(f):
                ways += 1
                ans.add(parts)
        assert len(ans) == 1
        return ans.pop(), ways

    def decode(u, edges, depth, stamps, headers):
        if u.bit_count() <= cutoff:
            return (u,(),(u,),())
        local = tuple((x,y) for x,y in edges if x & u and y & u)
        degrees = tuple(sum(j >= depth for j in stamps[b]) for b in bits(u))
        blocks, ways = reconstruct(u,local,degrees)
        stats['ambiguous_forests'] += ways > 1
        trig = next(headers)
        children = sorted(v for a in blocks for v in forest(a & ~sum(trig),local)[0])
        return (u,trig,blocks,tuple(decode(v,local,depth+1,stamps,headers) for v in children))

    distinct = set()
    decoded = {}
    for tree,lifts in trees(0,E):
        assert tree not in distinct
        distinct.add(tree)
        stats['multi_trigger'] += len(tree[1]) > 1
        stats['nested'] += any(k[3] for k in tree[3])
        stats['multiple_lifts'] += len(lifts) > 1
        for b in lifts:
            stamps = {x: [] for x in bits(E)}
            headers = []
            edges = exchange(b)
            roundtrip(tree, edges, cutoff, bits, forest, reconstruct, stats)
            encode(tree,edges,0,stamps,headers)
            key = (b,tuple(tuple(row) for row in stamps.values()),tuple(headers))
            assert decoded.setdefault(key,tree) == tree
            stream = iter(headers)
            assert decode(E,edges,0,stamps,stream) == tree
            assert next(stream,None) is None
            stats['codes'] += 1
    assert len(distinct) == count(0,E)
    stats['trees'] += len(distinct)


if __name__ == '__main__':
    stats = Counter()
    for mat in range(512):
        audit([1,2,4]+[(mat >> i) & 7 for i in (0,3,6)],3,1,stats)
    print('All binary [I3 | A]:', dict(stats))
    for cols in ([1,2,4,8,3,6,12,9], [1,2,4,8,3,3,3,3],
                 [1,2,4,8,3,7,13,15], [1,2,4,8,5,5,10,10]):
        audit(cols,2,2,stats)
    print('Including eight-label cases:', dict(stats))
    assert all(stats[k] for k in ('nested','multi_trigger','multiple_lifts','ambiguous_forests','tagged_edges'))
