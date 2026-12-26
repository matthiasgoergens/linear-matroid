"""Exercise local promotions against a maximum Hall obstruction over GF(2)."""
from itertools import groupby, combinations
from random import Random
from interval_factor import indices, inverse
from rank_split import rank
import batch_span


def check(a,b,aux,p,q,rng):
    n = len(a)
    X,Y = set(range(n)),set(range(n,2*n))
    P,Q = ({x:i for i,x in enumerate(t)} for t in (p,q))
    row = list(range(2*n))
    col = row.copy()
    def merge(c,x,y):
        c[:] = [c[x] if z == c[y] else z for z in c]
    for j,v in enumerate(inverse(a)):
        for x in indices(v):
            if Q[n+j]<Q[x]:
                merge(row,x,n+j)
    def supp(m,x):
        return {n+i for i in indices(m[x])}
    for x in X:
        for y in supp(b,x):
            if P[x]<P[y]:
                merge(col,x,y)
    edge = {x:{y for y in Y if row[x]==row[y] and col[x]==col[y]
               and P[x]<P[y] and Q[y]<Q[x]} for x in X}
    D = max(({i for i in indices(bits)} for bits in range(1<<n)),
            key=lambda d:len(d)-len(set().union(*(edge[x] for x in d))))
    S = Y-set().union(*(edge[x] for x in D))
    reach = {i:{i} for i in row}
    for x in X:
        for y in supp(a,x):
            reach[row[y]].add(row[x])
    for i in reach:
        for j in reach:
            if i in reach[j]:
                reach[j] |= reach[i]
    group = [min(j for j in reach[i] if i in reach[j]) for i in row]

    def wins(m,w,u):
        basis = [1<<(y-n) for y in w]
        out = set()
        for x in p:
            if x in u:
                v = m[x] if x<n else 1<<(x-n)
                if rank(basis+[v])>len(basis):
                    out.add(x)
                    basis.append(v)
        return out

    events = []
    for g in set(group):
        side = {x for x in X if group[x]==g}
        live = {y for y in Y if group[y]==g}
        assert side <= wins(a,Y-live,side|live)
        for is_y,run in groupby((x for x in q if group[x]==g),key=Y.__contains__):
            if not is_y:
                continue
            ys = set(run)
            batch = ys&S
            if batch:
                use = {x for x in side if P[x]<max(P[y] for y in batch) and supp(a,x)&live}
                before = wins(a,Y-live,use|live)
                after = wins(a,(Y-live)|batch,use|(live-batch))
                if lost := (before-after)&D:
                    events.append((g,use,live.copy(),batch,lost))
            live -= ys
    assert sum(len(e[-1]) for e in events)>=len(D)+len(S)-n
    count = 0
    for size in range(1,min(4,len(events))+1):
        for es in combinations(events,size):
            if len({e[0] for e in es}) < size:
                continue
            if any(supp(a,x)&v for i,u,*_ in es for j,_,v,*_ in es if i!=j for x in u):
                continue
            use,live,batch,lost = (set.union(*(e[j] for e in es)) for j in range(1,5))
            k = {x for x in X if not (supp(a,x)|supp(b,x))&live}
            price = rank([aux[x] for x in k|use])-rank([aux[x] for x in k])
            assert len(lost)<=4*price
            colors = list({row[y] for y in batch})
            answers = []
            for mask in range(1<<len(colors)):
                red = {colors[i] for i in indices(mask)}
                w = (Y-live)|{y for y in batch if row[y] in red}
                left,right = (wins(m,w,use|(live-w)) for m in (a,b))
                assert len(left^right)<=2*price
                assert left&lost=={x for x in lost if row[x] not in red}
                answers.append(right)
            for x in lost:
                bit = 1 << colors.index(row[x])
                for mask, answer in enumerate(answers):
                    assert (x in answer)==(x in answers[mask^bit])
            count += size>1
    return len(events),count


if __name__ == '__main__':
    batch_span.check = check
    rng = Random(277)
    results = [batch_span.trial(rng) for _ in range(1000)]
    # Dense inverse at X, direct path at Y, all events with positive demand.
    for n in range(2,12):
        a = [1]+[3 << (i-1) for i in range(1,n)]
        q = [z for i in range(n) for z in (n+i,i)]
        results.append(check(a,[0]*n,a,list(range(2*n)),q,rng))
    print('events, simultaneous tests:', [sum(t) for t in zip(*results)])
