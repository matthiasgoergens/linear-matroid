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
    mass = [sum(l<t<=h and p<=t<=q for t in dates) for l,h in parts]
    total = sum(p<=t<=q for t in dates)
    assert total>0
    heavy = [j for j,w in enumerate(mass) if k*w>=total]
    assert len(heavy)<=k
    return heavy+[j for j,(l,h) in enumerate(parts) if l<p<=h or l<q<=h]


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
                    I = past[z]
                    flag = region(I,s)
                    p,q = restrict(1,h,I,flag)
                    a,b = I
                    mu = lambda i,j: sum(i<t<=j for t in dates)
                    cheap = (flag==0 and b>=l or flag==1 and a<=r or
                             flag==2 and (a>=l or b<=r or k*mu(l,r)>=mu(a,b)))
                    if not cheap:
                        if flag==2:
                            assert a<l and r<b and k*mu(l,r)<mu(a,b)
                            hits['nested'] += 1
                        continue
                    for w in earlier:
                        if rng.random()<.65:
                            p,q = restrict(p,q,past[w],region(past[w],s))
                    assert p<=s<=q
                    opts = options(parts,p,q,dates,k)
                    assert j in opts and len(opts)<=k+2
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
    assert 1 not in options(second,1,6,list(range(1,7)),2)
    assert 1 in options(second,1,6,list(range(1,7)),3)


if __name__=='__main__':
    strict_example()
    rng = Random(211)
    stats = sum((trial(rng) for _ in range(250)),Counter())
    print(stats)
    assert stats['decoded']
