"""Exercise the range decoder with genuine conditional slot bins.

A public row order is fixed per trial. The posterior is over permutations
of all labels with the same anchor order. The hidden graph is that of a
binary representation at its optimum (basis vectors precede neighbours).
"""
from collections import Counter
from random import Random
from check_ambiguous_flood import close


def bins(law,y,h,den):
    freq = Counter()
    for x,w in law.items():
        freq[x[y]] += w
    total = sum(law.values())
    out, mass = [], 0
    for j in range(h+1):
        if not out or den*(mass+freq[j])>total:
            out.append([j,j])
            mass = 0
        mass += freq[j]
        out[-1][1] = j
    return list(map(tuple,out))


def region(interval, s):
    a,b = interval
    return 0 if b<s else 1 if s<=a else 2


def restrict(p,q,interval,flag):
    a,b = interval
    if flag==0:
        return max(p,b+1),q
    if flag==1:
        return p,min(q,a)
    return max(p,a+1),min(q,b)


def options(parts,p,q,dates,k):
    clipped = {t for t in dates if p<=t<=q}
    total = len(clipped)
    assert total>0
    mass = [sum(l<t<=h for t in clipped) for l,h in parts]
    heavy = [j for j,w in enumerate(mass) if k*w>=total]
    assert len(heavy)<=k
    cuts = [j for j,(l,h) in enumerate(parts) if l<p<=h or l<q<=h]
    return sorted(set(heavy+cuts))


def check_source(parts,j,s,dates,k,source,extras=()):
    """Check the encoder's decision, then identify how the bin is listed."""
    l,r = parts[j]
    a,b = source
    dates = {t for t in dates if t>0}
    assert s in dates and l<s<=r
    flag = region(source,s)
    mu = lambda i,j: sum(i<t<=j for t in dates)
    cheap = (flag==0 and b>=l or flag==1 and a<=r or
             flag==2 and (a>=l or b<=r or k*mu(l,r)>=mu(a,b)))
    disjoint = b<l or r<a
    nested = a<l and r<b and k*mu(l,r)<mu(a,b)
    assert cheap == (not disjoint and not nested)
    if not cheap:
        return 'nested' if nested else 'disjoint'

    p,q = restrict(1,parts[-1][1],source,flag)
    for other in extras:
        p,q = restrict(p,q,other,region(other,s))
    assert p<=s<=q
    opts = options(parts,p,q,dates,k)
    assert j in opts and len(opts)<=k+2
    if l<p<=r:
        return 'left'
    if l<q<=r:
        return 'right'
    return 'heavy'


def trial(rng):
    n,h,k,den = 36,10,2,3
    order = list(range(n))
    rng.shuffle(order)
    anchors = set(order[:h])
    rows = order[h:]
    population = []
    for _ in range(90):
        v = rng.sample(rows,len(rows))
        for i,a in enumerate(order[:h]):
            v.insert(rng.randrange(len(v)+1),a)
        it = iter(order[:h])
        v = [next(it) if z in anchors else z for z in v]
        population.append(v)
    actual = rng.choice(population)
    slots = lambda v: tuple(sum(v.index(a)<v.index(y) for a in anchors) for y in range(n))
    law = Counter()
    for v in population:
        law[slots(v)] += rng.randint(1,8)
    truth = slots(actual)
    B = set(rng.sample(order,n//2))
    Y = set(order)-B
    edges = {(x,y) for x in B for y in Y if actual.index(x)<actual.index(y)
             and rng.random()<.32}
    groups,roots = close(B,edges,actual,rng.randint(2,8))
    dates = [truth[r]+int(r in anchors) for r in roots]
    block = {v:i for i,g in enumerate(groups) for v in g}
    past = {v:(truth[v],truth[v]) for v in anchors}
    hits = Counter()
    for y in rows:
        parts = bins(law,y,h,den)
        j = next(i for i,(a,b) in enumerate(parts) if a<=truth[y]<=b)
        l,r = parts[j]
        after = {x:w for x,w in law.items() if l<=x[y]<=r}
        if y in Y and y not in roots and y in block and truth[y]<dates[block[y]]:
            s = dates[block[y]]
            if l<s<=r:
                assert sum(after.values())*den<=sum(law.values())
                hits['residual'] += 1
                earlier = groups[block[y]] & past.keys()
                # Single sources and arbitrary simultaneous extras.
                for z in earlier:
                    extras = (past[w] for w in earlier if rng.random()<.65)
                    how = check_source(parts,j,s,dates,k,past[z],extras)
                    hits[how] += 1
                    if how in ('left','right','heavy'):
                        hits['decoded'] += 1
        past[y] = l,r
        law = after
    return hits


def strict_example():
    # A conditional law with a six-date bin followed by a two-date bin.
    # Two labels suffice to test the local arithmetic, without a graph.
    law = Counter({(2,1):1,(2,2):1,(3,5):1,(7,5):6})
    first = bins(law,0,10,3)
    assert first[0]==(0,6)
    second = bins({x:w for x,w in law.items() if x[0]<=6},1,10,3)
    assert second[1]==(2,4)
    # With truth (2,2) and date 3 the target is strictly interior.
    # Counting all three copies of 3 would wrongly make it heavy at K=2.
    dates = [0,1,2,3,3,3,4,5,6]
    assert restrict(1,10,first[0],2)==(1,6)
    assert check_source(second,1,3,dates,2,first[0])=='nested'
    assert 1 not in options(second,1,6,dates,2)
    assert check_source(second,1,3,dates,3,first[0])=='heavy'
    assert check_source(second,1,3,dates,3,first[0],[(1,1),(5,5)])=='heavy'
    # Equal lower or upper bin ends force a cut even below the heavy threshold.
    assert check_source(second,1,3,range(1,8),2,(2,7))=='left'
    assert check_source(second,1,3,[1,2,3],2,(0,4))=='right'


def clipped_example():
    parts = [(0,2),(3,5),(6,8),(9,11),(12,14)]
    # Two heavy bins and two different endpoint cuts attain K+2.
    # Dates outside [2,11] cannot inflate the numerator or denominator.
    dates = [1,4,5,7,8,13,14]
    assert options(parts,2,11,dates,2)==[0,1,2,3]
    # Date 6 separates slots 5 and 6, so it counts only in the denominator.
    assert options(parts,2,11,dates+[6],2)==[0,3]
    assert options(parts,2,11,dates+[4]*10,2)==[0,1,2,3]


if __name__=='__main__':
    strict_example()
    clipped_example()
    print('Targeted checks passed for strict nesting, heavy-only replies, both cuts and clipping')
    rng = Random(211)
    stats = sum((trial(rng) for _ in range(250)),Counter())
    print(stats)
    assert stats['decoded']
