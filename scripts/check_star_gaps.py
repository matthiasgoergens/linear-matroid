"""Check price cuts and low-indegree menus on small bipartite graphs."""
from itertools import combinations, product
from random import Random


def star_bound(N, k):
    # An induced packing exists exactly when each chosen target has
    # k sources private among the chosen targets.
    for size in range(len(N), 0, -1):
        for group in combinations(range(len(N)), size):
            if all(len(N[i].difference(*(N[j] for j in group if i != j))) >= k
                   for i in group):
                return size
    return 0


def audit(N, source, target, k, d, t):
    T = [set(sorted(A, key=lambda x: (source[x], x), reverse=True)[:k]) for A in N]
    live = {i for i, A in enumerate(N) if len(A) >= k}
    upper = {i: max(source[x] for x in N[i]) for i in live}
    parents = {j: {i for i in live if i != j and T[i] & N[j]} for j in live}
    assigned, low = {}, {}
    high = 0
    while live:
        incoming = {j: live & parents[j] for j in live}
        menu = {j for j in live if len(incoming[j]) < d}
        assert len(menu) <= (2*d - 1)*t
        j = min(live, key=lambda i: (upper[i], -len(incoming[i]), i))
        u = upper[j]
        if j in menu:
            assert {i for i in live if upper[i] == u} <= menu
            low[u] = low.get(u, 0) + 1
            assert low[u] <= (2*d - 1)*t
        else:
            assert u not in low
            high += 1
        removed = incoming[j] | {j}
        for i in removed:
            assigned[i] = u
            assert min(source[x] for x in T[i]) <= u <= upper[i] <= target[i]
        live -= removed

    prices = [min((assigned[i] for i, A in enumerate(N) if x in A - T[i]),
                  default=source[x]) for x in range(len(source))]
    edges = [(x, i) for i, A in enumerate(N) for x in A - T[i]]
    assert all(source[x] <= prices[x] <= assigned[i] <= target[i] for x, i in edges)
    return high, sum(low.values()), len(edges)


if __name__ == '__main__':
    totals = []
    for bits in range(1 << 9):
        N = [{x for x in range(3) if bits >> (3*i+x) & 1} for i in range(3)]
        for k in (1, 2, 3):
            t = star_bound(N, k)
            for slots in product(range(2), repeat=6):
                source, target = slots[:3], slots[3:]
                if all(source[x] <= target[i] for i, A in enumerate(N) for x in A):
                    for d in (1, 2, 3):
                        totals.append(audit(N, source, target, k, d, t))
    rng = Random(514)
    for _ in range(500):
        source = [rng.randrange(4) for _ in range(10)]
        target = [rng.randrange(4) for _ in range(8)]
        N = [{x for x, s in enumerate(source) if s <= v and rng.randrange(2)}
             for v in target]
        k, d = rng.randint(1, 3), rng.randint(1, 4)
        totals.append(audit(N, source, target, k, d, star_bound(N, k)))
    high, low, edges = map(sum, zip(*totals))
    assert high and low and edges
    print(f"{len(totals)} cases passed with {high} high and {low} low pivots, "
          f"{edges} unmarked edges.")
