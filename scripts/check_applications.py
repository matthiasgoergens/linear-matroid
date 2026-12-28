"""Small independent checks for paper/applications.tex. Run python3 -B scripts/check_applications.py.

The reductions use the Python prototype. The small optima are computed
separately by enumerating matchings, schedules, subsequences or allocations.
"""
from itertools import combinations, product
from random import Random

from two_sided import Node, Solver, quota


def choose(t, weights, k):
    return Solver(weights).solve(quota((t,), (), k, k))


def market(rng):
    # Four vertices, parents indexed before children. Edge v leads to parent[v].
    parent = [None, 0, 0, 1]
    cap = [0] + [rng.randrange(3) for _ in parent[1:]]
    where = [rng.randrange(4) for _ in range(8)]
    price = [rng.randrange(10) for _ in where]
    buyers = set(range(rng.randrange(9)))
    sellers = set(range(8)) - buyers

    def build(v):
        children = [build(u) for u, p in enumerate(parent) if p == v]
        local = [i for i, vertex in enumerate(where) if vertex == v]
        d = len(buyers.intersection(Node(children, local).labels()))
        return quota(children, local, d - cap[v], d + cap[v])

    selected = Solver([-p for p in price]).solve(build(0))
    gain = sum(price[i] for i in buyers) - sum(price[i] for i in selected)
    paths = []
    for v in where:
        edges = set()
        while v:
            edges.add(v)
            v = parent[v]
        paths.append(edges)

    def best(left, available, capacity):
        if not left:
            return 0
        i, *rest = left
        value = best(rest, available, capacity)
        for j in available:
            edges = paths[i] ^ paths[j]
            if all(capacity[e] for e in edges):
                rem = [c - (v in edges) for v, c in enumerate(capacity)]
                value = max(value, price[i] - price[j] + best(rest, available - {j}, rem))
        return value

    assert gain == best(list(buyers), sellers, cap)


def schedule(rng):
    windows = [range(4), range(2), range(2, 4), range(1)]
    jobs = [rng.choice(windows) for _ in range(7)]
    values = [rng.randrange(10) for _ in jobs]

    def node(w, *children):
        return quota(children, [i for i, a in enumerate(jobs) if a == w], 0, len(w))

    root = node(windows[0], node(windows[1], node(windows[3])), node(windows[2]))
    chosen = choose(root, values, root.n - root.rejects)

    def best(i, free):
        if i == len(jobs):
            return 0
        return max([best(i+1, free)] + [values[i] + best(i+1, free - {s})
                                       for s in free.intersection(jobs[i])])

    assert sum(values[i] for i in chosen) == best(0, set(range(4)))


def parentheses(rng):
    signs = [rng.choice((-1, 1)) for _ in range(8)]
    reward = [rng.randrange(-5, 6) for _ in signs]
    height = rng.randrange(5)
    tree, closes = Node(), 0
    for i, sign in enumerate(signs):
        closes += sign == -1
        tree = quota((tree,), (i,), closes, closes + height)
    selected = choose(tree, [s*w for s, w in zip(signs, reward)], closes)
    kept = [(i in selected) == (s == 1) for i, s in enumerate(signs)]

    def score(bits):
        h = 0
        for take, sign in zip(bits, signs):
            h += take * sign
            if not 0 <= h <= height:
                return float("-inf")
        return sum(x*y for x, y in zip(bits, reward)) if h == 0 else float("-inf")

    assert score(kept) == max(map(score, product((0, 1), repeat=len(signs))))


def rounding(rng):
    # Fractional parts in tenths. Groups form two levels below the root.
    f = [rng.randrange(10) for _ in range(8)]
    groups = [range(3), range(3, 5), range(5), range(5, 8), range(8)]

    def bounds(g):
        s = sum(f[i] for i in g)
        return s//10, (s+9)//10

    def block(g):
        return quota((), [i for i in g if f[i]], *bounds(g))

    a, b, c, d, root = groups
    tree = Node((quota((block(a), block(b)), (), *bounds(c)), block(d)))
    for k in set(bounds(root)):
        chosen = choose(tree, f, k)
        feasible = [set(s) for s in combinations(range(8), k)
                    if all(f[i] for i in s) and all(
                        bounds(g)[0] <= len(set(s).intersection(g)) <= bounds(g)[1]
                        for g in groups)]
        assert chosen in feasible
        for p in (1, 2):
            def loss(s):
                return sum(abs(10*(i in s)-x)**p for i, x in enumerate(f))
            assert loss(chosen) == min(map(loss, feasible))


def allocate(rng):
    lists = [sorted([rng.randrange(-4, 8) for _ in range(3)], reverse=True)
             for _ in range(3)]
    k = rng.randrange(1, 8)
    tree = Node((quota((), range(6), 1, 4),), tuple(range(6, 9)))
    chosen = choose(tree, sum(lists, []), k)
    counts = [sum(i//3 == j for i in chosen) for j in range(3)]

    def gain(q):
        return sum(sum(row[:n]) for row, n in zip(lists, q))
    assert gain(counts) == max(gain(q) for q in product(range(4), repeat=3)
                               if sum(q) == k and 1 <= q[0]+q[1] <= 4)


if __name__ == "__main__":
    rng = Random(731)
    for check in (market, schedule, parentheses, rounding, allocate):
        for _ in range(250):
            check(rng)
        print(check.__name__, "250 cases passed")
