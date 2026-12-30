"""Recompute packet closures and projected binary supports on reduced caps."""
from collections import Counter
from itertools import permutations, product


def solve(cols, v):
    pivots = {}
    for name, vec in cols.items():
        support = {name}
        while vec.bit_length() in pivots:
            z, names = pivots[vec.bit_length()]
            vec ^= z
            support ^= names
        assert vec
        pivots[vec.bit_length()] = vec, support
    result = set()
    while v:
        z, names = pivots[v.bit_length()]
        v ^= z
        result ^= names
    return result


def components(vertices, adj):
    rest = set(vertices)
    while rest:
        part = set()
        todo = {rest.pop()}
        while todo:
            x = todo.pop()
            part.add(x)
            todo.update(adj[x] & rest)
            rest -= adj[x]
        yield part


def audit(height, degree, bottom, k, dates, stats):
    groups = [list(product(range(degree), repeat=d)) for d in range(height+1)]
    vectors = {}
    cells = {}
    node = {}
    cap = {}

    def unit(x):
        vectors[x] = 1 << len(vectors)
        return vectors[x]

    unit(('p', ()))
    for u in groups[-1]:
        for j in range(bottom):
            z = (u,j)
            cells[z] = dates[u][j]
            vectors['y',z] = unit(('a',z)) ^ unit(('z',z))
        node[u] = 3*bottom
    for level in reversed(range(height)):
        for u in groups[level]:
            size = 0
            for i in range(degree):
                g = u+(i,)
                v = unit(('p',g))
                for j in range(height+2):
                    v ^= unit(('f',(g,j)))
                vectors['q',g] = v
                cap[u] = node[g]+1+height
                size += node[g]+1+height+2+1+bottom//height*degree**(height-level-1)
            node[u] = size
    for z in cells:
        v = vectors['y',z]
        for j in range(height+1):
            v ^= vectors['p',z[0][:j]]
        vectors['b',z] = v

    bottom_cores = {}

    def visit(u, vec):
        if len(u) == height:
            bottom_cores[u] = vec
            return
        stats['nodes'] += 1
        current = [('p',u+(j,)) for j in range(degree)]
        basis = {x:v for x,v in vec.items() if x[0] in ('p','f','z') or
                 (x[0] in ('a','b') and (x[0] == 'b') == (cells[x[1]] <= len(u)))}
        rows = set(basis)
        cols = set(vec)-rows
        adj = {x:set() for x in vec}
        for x in cols:
            adj[x] = solve(basis, vec[x])
            for y in adj[x]:
                adj[y].add(x)
        assert len(list(components(vec, adj))) == 1
        future = set(rows)
        pending = set(cols)
        live = set(rows)
        closed = []
        for row in [None]+sorted(rows-set(current))+current:
            future.discard(row)
            stage = []
            for part in components(future | cols, adj):
                packet = part & cols
                if len(packet) <= k and packet & pending:
                    assert packet <= pending
                    pending -= packet
                    key = max(packet if row is None else packet & adj[row])
                    stage.append((key, packet))
            for key, packet in sorted(stage):
                live |= packet
                block = next(c for c in components(live, adj) if packet <= c)
                if len(block) > cap[u]:
                    assert packet == {('q',current[len(closed)][1])}
                    closed.append((block, key))
                    live -= block
        assert not pending and len(closed) == degree
        assert live == {('y',z) for z in cells if cells[z] == len(u)
                        and z[0][:len(u)] == u}
        assert not live & rows
        for block, key in closed:
            g = key[1]
            parts = list(components(block-{key}, adj))
            core = max(parts,key=len)
            assert all(c == core or len(c) == 1 for c in parts)
            assert len(core) <= cap[u]
            assert ('p',g) in core
            # Contract all external basis rows by projecting to coordinates of core.
            coords = {x:1 << j for j,x in enumerate(sorted(core & rows))}
            child = {x:sum(coords[y] for y in solve(basis,vec[x]) if y in coords)
                     for x in core}
            visit(g, child)

    visit((), vectors)
    stats['trees'] += 1
    return bottom_cores


if __name__ == '__main__':
    stats = Counter()
    for h in (2,3):
        leaves = list(product(range(2),repeat=h))
        first = None
        for seed in range(16):
            ds = list(permutations(range(h)))
            dates = {u:ds[((seed >> (i % 4))+i) % len(ds)] for i,u in enumerate(leaves)}
            for k in range(1,h+1):
                cores = audit(h,2,h,k,dates,stats)
                if first is None:
                    first = cores
                assert first == cores
    print(dict(stats))
