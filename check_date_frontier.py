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
    # The remainder uses only the graph, public bins, trigger header,
    # masks, possible edges and the transmitted histogram and tape.
    adj = {x:{x} for x in B|Y}
    for a,b in edges:
        adj[a].add(b)
        if (a,b) in U:
            adj[b].add(a)
    for a in T:
        for b in T:
            if interval[a][1]<interval[b][0]:
                adj[a].add(b)
    for r in roots:
        for v in T:
            if interval[v][1]<slots[r]:
                adj[v].add(r)
            if slots[r]<interval[v][0]:
                adj[r].add(v)
    for v in sorted(adj):
        for a in adj:
            if v in adj[a]:
                adj[a].update(adj[v])
    forced = {a for a in T if any(r in adj[a] and a in adj[r] for r in roots)}
    T -= forced
    rel = {(a,b) for a in T for b in T if b in adj[a] and
           (a not in adj[b] or a<b)}
    hist = Counter(dates[a] for a in T)
    answer,msg,w,joins = frontier(T,rel,hist,dates=dates)
    assert answer=={a:dates[a] for a in T} and w<3
    assert frontier(T,rel,hist,tape=msg)[0]==answer
    return len(T),len(forced),packs,joins,int(U!=E)


if __name__=='__main__':
    rng = Random(540)
    totals = list(map(sum,zip(*(trial(rng) for _ in range(1500)))))
    print('Decoded, forced, packs, joins, alternative edge sets:',totals)
    assert all(totals)
