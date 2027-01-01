"""Exercise the row projection and inversion matching over GF(3)."""
from collections import defaultdict
from random import Random


def greedy(cols, order, removed=()):
    pivots = {}
    for e in order:
        v = {i: c for i, c in cols[e].items() if i not in removed}
        while v:
            k = min(v)
            if k not in pivots:
                pivots[k] = (e, {i: c*v[k] % 3 for i, c in v.items()})
                break
            a = v[k]
            for i, c in pivots[k][1].items():
                v[i] = (v.get(i, 0)-a*c) % 3
                if not v[i]:
                    del v[i]
    return {e for e, _ in pivots.values()}


def forest(cols, selected, removed=()):
    adj = defaultdict(set)
    for e in selected:
        for x in cols[e]:
            for y in cols[e]:
                if x != y and x not in removed and y not in removed:
                    adj[x].add(y)
    return adj


def check(rng, n, T):
    E = list(range(2*n))
    cols = [{i: rng.choice((1, 2)) for i in rng.sample(range(n), rng.choice([1, 2, 2, 2]))}
            for _ in E]
    p, q = rng.sample(E, len(E)), rng.sample(E, len(E))
    G, H = greedy(cols, p), greedy(cols, q)
    adj = forest(cols, G)
    depth = {}
    for x in range(n):
        if x not in depth:
            depth[x] = 0
            todo = [x]
            for a in todo:
                for b in adj[a]:
                    if b not in depth:
                        depth[b] = depth[a]+1
                        todo.append(b)
    buckets = [[x for x in depth if depth[x] % T == j] for j in range(T)]
    removed = min(buckets, key=len)
    A, B = greedy(cols, p, removed), greedy(cols, q, removed)
    assert A <= G and B <= H and T*len(removed) <= n
    adj = forest(cols, A, removed)
    opts = defaultdict(list)
    for x in A-B:
        for y in B-A:
            if len(greedy(cols, list(A-{x})+[y], removed)) != len(A):
                continue
            reach = set(cols[y])-set(removed)
            for _ in range(4*T):
                reach |= {j for i in reach for j in adj[i]}
            assert reach.intersection(cols[x])
            assert p.index(x) < p.index(y)
            if q.index(y) < q.index(x):
                opts[x].append(y)
    mate = {}

    def augment(x, seen):
        for y in opts[x]:
            if y not in seen:
                seen.add(y)
                if y not in mate or augment(mate[y], seen):
                    mate[y] = x
                    return True
        return False

    for x in A-B:
        assert augment(x, set())
    kept = sum(x not in H and y not in G for y, x in mate.items())
    assert len(G-H)-kept <= len(G-A) <= len(removed)
    return kept


if __name__ == "__main__":
    rng = Random(872)
    print(sum(check(rng, rng.randint(4, 25), rng.randint(2, 7))
              for _ in range(1000)), "retained pairs across 1000 ternary tests")
