"""Round-trip the hierarchy on reduced caps and test all covered directions.

Vertex numbers are public ID bits. Within rows the order is increasing
ID, so any claimed x < y must follow from x <= max row adjacent to y.
"""
from collections import Counter
from itertools import product
from random import Random
from check_future_trees import bits, forest


def audit(rows, cols, edges, k, cap, stats):
    root = rows | cols
    adj = {v: 0 for v in bits(root)}
    for x, y in edges:
        adj[x] |= y
        adj[y] |= x

    def groups(u):
        return forest(u, edges)[0]

    def contacts(a, b):
        return [(x,y) for x,y in edges if x & a and y & b]

    def packets(u):
        pending = u & cols
        for p in [0, *bits(u & rows)]:
            future = u & rows & ~(2*p-1) if p else u & rows
            stage = []
            for c in groups((u & cols) | future):
                q = c & cols
                if q & pending and q.bit_count() <= k:
                    assert q & pending == q
                    key = max(bits(q & adj[p] if p else q))
                    stage.append((p, key, q))
                    pending ^= q
            yield from sorted(stage)
        assert not pending

    def deg(es):
        return Counter(x for e in es for x in e)

    def read(u, d):
        # Search from the opposite tie order. A solution must exist.
        def search(i, left, chosen):
            if not left:
                yield forest(u, chosen)[0]
                return
            for j in range(i, len(edges)):
                x, y = edges[j]
                if left[x] and left[y]:
                    es = chosen + [(x, y)]
                    if len(forest(u, es)[1]) == len(es):
                        yield from search(j+1, left-Counter([x,y]), es)
        return next(search(0, +d, []))

    dates = {x: [] for x in bits(root)}
    atoms, headers, actual = [], [], {}

    def encode(u, depth):
        if u.bit_count() <= k:
            atoms.extend(groups(u))
            return forest(u, edges)[1], 0
        live = u & rows
        blocks, triggers = [], []
        for p, key, q in packets(u):
            live |= q
            c = next(v for v in groups(live) if v & q)
            assert c & q == q
            if c.bit_count() > cap(u.bit_count()):
                blocks.append(c)
                triggers.append((p, key, q))
                atoms.extend(bits(q))
                live ^= c
        tail = groups(live)
        actual[u] = (tuple(blocks), tail)
        parts = blocks.copy()
        attach = []
        for v in tail:
            before = [i for i,c in enumerate(blocks) if contacts(c,v)]
            if before and v.bit_count() <= k:
                i = max(before)
                parts[i] |= v
                attach.append(min(contacts(blocks[i],v)))
                stats['rejoined'] += 1
            else:
                parts.append(v)
        corrections = {}
        headers.append((triggers, corrections))
        child = {}
        for c, (_,_,q) in zip(blocks,triggers):
            for v in groups(c ^ q):
                child[v] = c
        for v in tail:
            child[v] = v
        assert all(v != u for v in child)
        kept = []
        for v in sorted(child):
            es, count = encode(v, depth+1)
            whole = forest(v, es+edges)[1]
            extra = whole[len(es):]
            assert len(whole) == v.bit_count()-1
            free = max(0, count-1)
            corrections[v] = list(deg(extra[:free]).elements())
            for x, y in extra[free:]:
                dates[x].append(depth+1)
                dates[y].append(depth+1)
                stats['dated'] += 1
            kept.extend(whole)
        for c, (_, _, q) in zip(blocks,triggers):
            prior = [(x,y) for x,y in kept if x & c and y & c]
            extra = forest(c, prior+edges)[1][len(prior):]
            for x,y in extra:
                assert y & q
                v = next(v for v in child if v & x)
                corrections[v].append(x)
            assert len(extra) == q.bit_count()-1 + sum(b == c for b in child.values())
            kept.extend(extra)
        kept.extend(attach)
        assert forest(u, kept) == (tuple(sorted(parts)), kept)
        return kept, len(blocks)

    top, _ = encode(root, 0)
    atom_code = deg([e for v in atoms for e in forest(v, edges)[1]])
    recovered = read(root, atom_code)
    assert recovered == tuple(sorted(atoms))
    stream = iter(headers)
    covered = set()

    def emit(xs):
        prior = []
        for x in xs:
            if x & rows:
                prior.append(x)
            else:
                for a in prior:
                    assert a <= max(bits(adj[x]))
                    covered.add((a,x))

    def decode(u, depth, d):
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'],depth)
        if u.bit_count() <= k:
            for y in bits(u & cols):
                emit([*bits(adj[y] & u), y])
            return
        triggers, corrections = next(stream)
        parts = list(read(u, d))
        blocks, child = [], []
        d = d.copy()
        for p,key,q in triggers:
            a = next(b for b in parts if b & q)
            parts.remove(a)
            marked = a & adj.get(p,0) & ~(2*key-1)
            remove = [v for v in recovered if v & marked]
            c = a ^ sum(remove)
            for v in remove:
                d.subtract(min(contacts(c,v)))
            parts.extend(remove)
            blocks.append(c)
            child.extend(groups(c ^ q))
        assert (tuple(blocks), tuple(sorted(parts))) == actual[u]
        child.extend(parts)
        stamps = {}
        for i, (c, (_,_,q)) in enumerate(zip(blocks,triggers)):
            private = [x for x in bits(c & rows) if not adj[x] & u & ~q]
            for y in bits(q):
                emit([x for x in private if adj[x] & y]+[y])
                stamps[y] = i
            for x in bits(c & rows):
                cross = adj[x] & u & ~c
                if cross or (adj[x] & q and x not in private):
                    stamps[x] = i
                for y in bits(cross):
                    stamps[y] = max(i, stamps.get(y,-1))
        emit(sorted(stamps, key=lambda x:(stamps[x], bool(x & cols), x)))
        for v in sorted(child):
            sub = Counter({x:d[x]-dates[x].count(depth+1) for x in bits(v)})
            sub.subtract(corrections[v])
            assert all(b >= 0 for b in sub.values())
            decode(v, depth+1, sub)

    decode(root, 0, deg(top))
    assert next(stream, None) is None
    assert set(edges) <= covered
    stats['graphs'] += 1


if __name__ == '__main__':
    stats = Counter()
    for r, s in [(3,3), (3,4), (4,3)]:
        rows = (1 << r)-1
        cols = ((1 << s)-1) << r
        pairs = list(product(bits(rows), bits(cols)))
        for mask in range(1 << len(pairs)):
            es = [e for i,e in enumerate(pairs) if mask >> i & 1]
            for k in (1,2,3):
                audit(rows,cols,es,k,lambda m: max(k, m//2),stats)
    rng = Random(231)
    for _ in range(500):
        r = rng.randrange(4,9)
        rows, cols = (1 << r)-1, ((1 << r)-1) << r
        es = [e for e in product(bits(rows),bits(cols)) if rng.random() < 0.31]
        rng.shuffle(es)
        k = rng.randrange(1,5)
        audit(rows,cols,es,k,lambda m: max(k,2*m//3),stats)
    assert stats["depth"] >= 3 and stats["rejoined"] and stats["dated"]
    print(dict(stats))
