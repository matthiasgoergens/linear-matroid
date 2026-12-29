"""Test winner clocks, including ties, partial coverage and order decoding."""
from itertools import product
from check_cell_closing import components, subset


def check(n, winners, edges, adj, clocks, cap):
    picked = set(clocks)
    graph = picked | (set(range(1,n+1))-winners)
    times = {x:(clocks[x],x) for x in picked}
    for y in graph-picked:
        times[y] = max((times[x] for x in adj[y] & picked), default=(0,0))
    live, pieces, stamps, triggers = set(), {}, {}, []
    for date in sorted(set(times.values())):
        fresh = {x for x in graph if times[x] == date}
        live.update(fresh)
        for block in list(components(live,adj)):
            if len(block) <= cap:
                continue
            f = block & fresh
            z = date[1]
            assert f & picked == {z} and adj[z] & f
            triggers.append(z)
            for part in components(block-f,adj):
                assert len(part) <= cap
                for x in part:
                    pieces[x] = min(part)
            for x in f:
                pieces[x] = min(f)
            for x in block & picked:
                stamps[x] = clocks[z]
            live -= block
    for part in components(live,adj):
        assert len(part) <= cap
        for x in part:
            pieces[x] = min(part)
    assert set(pieces) == graph and len(triggers)*(cap+1) <= n
    assert [clocks[x] for x in triggers] == sorted(clocks[x] for x in triggers)
    crossings = 0
    for x,y in edges:
        if x in picked and pieces[x] != pieces[y]:
            assert x <= stamps[x] < y
            crossings += 1
    return crossings


if __name__ == '__main__':
    total = cross = 0
    for n in range(1,6):
        for mask in range(1<<n):
            winners = subset(range(1,n+1),mask)
            outside = set(range(1,n+1))-winners
            possible = [(x,y) for x in winners for y in outside if x < y]
            for g in range(1<<len(possible)):
                edges = subset(possible,g)
                adj = [set() for _ in range(n+1)]
                for x,y in edges:
                    adj[x].add(y)
                    adj[y].add(x)
                rows = sorted(x for x in winners if adj[x])
                for vals in product(*[[None,*range(x,min(adj[x]))] for x in rows]):
                    clocks = {x:v for x,v in zip(rows,vals) if v is not None}
                    for cap in range(1,n+1):
                        cross += check(n,winners,edges,adj,clocks,cap)
                        total += 1
    print(f'{total} cases, {cross} crossing prices checked')
