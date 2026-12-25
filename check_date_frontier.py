"""Decode weak orders from live group insertions and packed path degrees."""
from collections import Counter, deque
from itertools import combinations
from random import Random
from check_ambiguous_flood import close


def frontier(targets, rel, hist, *, dates=None, tape=None):
    # The decoder has no access to dates.
    remaining = set(targets)
    groups, output, words = [], {}, []
    joins = width = 0
    for s in sorted(hist.elements()):
        old = {x for g in groups for x in g}
        eligible = {v for v in remaining if not any((x,v) in rel for x in remaining)}
        assert old <= eligible
        for v in sorted(eligible-old):
            if dates is None:
                a = tape[len(words)]
            else:
                a = sum(2*(dates[g[0]]<dates[v])+(dates[g[0]]==dates[v]) for g in groups)
            words.append(a)
            assert 0<=a<=2*len(groups)
            if a%2:
                groups[a//2].append(v)
                joins += 1
            else:
                groups.insert(a//2,[v])
        width = max(width,len(groups))
        x = groups[0].pop(0)
        if not groups[0]:
            groups.pop(0)
        output[x] = s
        remaining.remove(x)
    return output,words,width,joins


def possible(edges,deg):
    # A forced edge is legal iff the other stubs still match.
    left,right = deg
    def ok(x,y):
        A,B = list(left.elements()),list(right.elements())
        A.remove(x)
        B.remove(y)
        mate = {}
        def augment(i,seen):
            for j,b in enumerate(B):
                if j not in seen and (A[i],b) in edges:
                    seen.add(j)
                    if j not in mate or augment(mate[j],seen):
                        mate[j] = i
                        return True
            return False
        return all(augment(i,set()) for i in range(len(A)))
    return {(x,y) for x,y in edges if left[x] and right[y] and ok(x,y)}


def constraints(labels,edges,U,interval,header):
    """Decode using public data only. Intervals have inclusive endpoints."""
    adj = {x:{x} for x in labels}
    for a,b in edges:
        adj[a].add(b)
        if (a,b) in U:
            adj[b].add(a)
    for a in interval:
        for b in interval:
            if interval[a][1]<interval[b][0]:
                adj[a].add(b)
    for r,date in header.items():
        for v,(lo,hi) in interval.items():
            if hi<date:
                adj[v].add(r)
            if date<lo:
                adj[r].add(v)
    for v in sorted(adj):
        for a in adj:
            if v in adj[a]:
                adj[a].update(adj[v])

    forced = {}
    for a in interval:
        known = {date for r,date in header.items() if r in adj[a] and a in adj[r]}
        if known:
            assert len(known)==1
            forced[a], = known
    live = interval.keys() - forced.keys()
    rel = {(a,b) for a in live for b in live if b in adj[a] and
           (a not in adj[b] or a<b)}
    return forced,rel


def check_trigger_paths():
    # Trigger 20 at date 5 shares a component with 11. Root 12 can
    # reach 20, and 20 can reach 13, but neither has its date forced.
    # The broad bins of 12 and 13 overlap both narrow bins. The
    # deductions 10 <= 13 and 12 <= 14 each need a trigger comparison.
    interval = {10:(1,4), 11:(1,8), 12:(1,8), 13:(1,8), 14:(6,8)}
    header = {20:5, 21:3, 22:4, 23:6, 24:7}
    labels = {1,2} | interval.keys() | header.keys()
    U = {(1,11),(1,20),(2,12)}
    edges = U | {(2,20),(1,13)}
    forced,rel = constraints(labels,edges,U,interval,header)
    assert forced == {11:5}
    assert rel == {(10,13),(10,14),(12,13),(12,14)}

    # Equality at an endpoint gives no strict separation.
    interval.update({10:(1,5), 14:(5,8)})
    forced,rel = constraints(labels,edges,U,interval,header)
    assert forced == {11:5}
    assert rel == {(12,13)}


def trial(rng):
    B,Y = set(range(30)),set(range(30,63))
    seq = rng.sample(sorted(B|Y),63)
    pos = {x:i for i,x in enumerate(seq)}
    edges = {(x,y) for x in B for y in Y if pos[x]<pos[y] and rng.random()<.11}
    groups,roots = close(B,edges,seq,rng.randrange(4,10))
    slots = {x:pos[x]//6 for x in seq}
    dates,paths,interval = {},{},{}
    for g,r in zip(groups,roots):
        path = {r:[r]}
        todo = deque([r])
        while todo:
            v = todo.popleft()
            for z in sorted(g-path.keys()):
                if (v,z) in edges or (z,v) in edges:
                    path[z] = [z]+path[v]
                    todo.append(z)
        for y in (g & Y)-{r}:
            if slots[y]<slots[r]:
                paths[y] = path[y][:3]
                dates[y] = slots[r]
                interval[y] = rng.randint(0,slots[y])+1,rng.randint(slots[r],11)
    T = set(paths)
    def independent(a,b):
        return dates[a]!=dates[b] and all((x,z) not in edges and (z,x) not in edges
              for x in paths[a] for z in paths[b])
    packs = 0
    for S in combinations(sorted(T),3):
        if (T.issuperset(S) and all(len(paths[x])==3 for x in S)
            and all(independent(a,b) for a,b in combinations(S,2))
            and max(interval[x][0] for x in S)<=min(interval[x][1] for x in S)):
            T.difference_update(S)
            packs += 1
    E = {(a,b) if a in B else (b,a) for y in T
         for a,b in zip(paths[y],paths[y][1:])}
    U = possible(edges,(Counter(a for a,b in E),Counter(b for a,b in E)))
    assert E<=U
    expected = {x:dates[x] for x in T}
    header = {r:slots[r] for r in roots}
    forced,rel = constraints(B|Y,edges,U,{x:interval[x] for x in T},header)
    assert all(dates[x] == date for x,date in forced.items())
    T -= forced.keys()
    assert all(dates[a] <= dates[b] for a,b in rel)
    hist = Counter(dates[a] for a in T)
    answer,msg,w,joins = frontier(T,rel,hist,dates=dates)
    assert answer | forced == expected and w<3
    assert frontier(T,rel,hist,tape=msg)[0]==answer
    return len(T),len(forced),packs,joins,int(U!=E)


if __name__=='__main__':
    check_trigger_paths()
    rng = Random(540)
    totals = list(map(sum,zip(*(trial(rng) for _ in range(1500)))))
    print('Decoded, forced, packs, joins, alternative edge sets:',totals)
    assert all(totals)
