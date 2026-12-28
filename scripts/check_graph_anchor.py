"""Test propagated endpoints and the outside decoder for both orientations."""
from random import Random
from check_block_anchor import scan


def check(rng, n, limit, reverse):
    ids = list(range(n))
    w = rng.sample(range(10, 10000), n)
    # For R reverse the actual and endpoint orders, then restore for greedy.
    sign = -1 if reverse else 1
    keys = [sign*x for x in w]
    graph = [{i} for i in ids]
    for i in ids:
        j = (i+1) % n
        graph[i].add(j)
        graph[j].add(i)
    for i in rng.sample(ids, n//2):
        j = rng.choice(ids)
        graph[i].add(j)
        graph[j].add(i)
    points = set(rng.sample(ids, rng.randrange(n//2+1)))
    raw = [keys[i] if i in points else -20000 - i for i in ids]
    for i in set(ids)-points:
        if rng.randrange(2):
            raw[i] = keys[i] - rng.random()*2000
    src = {}
    for i in sorted(ids, key=keys.__getitem__):
        src[i] = max([i]+[src[j] for j in graph[i] if keys[j] < keys[i]],
                     key=raw.__getitem__)
    groups = {j: {i for i in ids if src[i] == j} for j in ids}
    pos = {}
    for j, group in groups.items():
        # For large groups choose the other extreme among available vertices.
        pending = set(group)
        while pending:
            avail = [v for v in pending if not any(
                keys[u] < keys[v] for u in pending & graph[v])]
            choose = min if len(group) <= limit else max
            v = choose(avail, key=keys.__getitem__)
            pending.remove(v)
            pos[v] = (raw[j], len(group)-len(pending))
    order = sorted(ids, key=pos.get, reverse=reverse)
    cols = rng.choices(range(2**(n//2)), k=n)
    basis = scan(cols, order)
    eligible = changes = hidden = 0
    for i in ids:
        if any(len(groups[j]) > limit for j in graph[i]):
            continue
        eligible += 1
        C = graph[i].union(*(groups[j] for j in graph[i]))
        assert all(pos[y] < pos[i] for y in C if keys[y] < keys[i])
        U = [y for y in order if y not in C]
        live = scan(cols, U) - scan(cols, U, C)
        assert len(live) <= len(C)
        P = set(order[:order.index(i)]) & C
        H = {y for y in U if y not in live and rng.randrange(2)}
        hidden += bool(H)
        known = [y for y in U if y not in H]
        outputs = []
        for X in (P, P | {i}):
            recovered = scan(cols, known, X | (H & basis))
            assert recovered | (H & basis) == scan(cols, U, X)
            outputs.append(recovered)
        changes += bool(outputs[0] - outputs[1])
    return eligible, changes, hidden


if __name__ == '__main__':
    rng = Random(97015)
    results = [check(rng, rng.randrange(5, 17), rng.randrange(1, 6), rev)
               for rev in (False, True) for _ in range(2000)]
    print('tests, pivots, nonempty hidden sets:', *map(sum, zip(*results)))
