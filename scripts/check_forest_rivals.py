"""Small exact checks for shared paths, rounded families and the binary grid."""
from itertools import permutations, product
from random import Random

from check_chain_rivals import extension, rank


def trial(rng, d):
    X, Y = set(range(d)), set(range(d, 2*d))
    a = [1 << i for i in range(d)] * 2
    for _ in range(5*d):
        i, j = rng.sample(sorted(Y), 2)
        a[i] ^= a[j]

    def r(s):
        return rank(a[i] for i in s)

    v = extension(rng, {i: {j for j in Y if r(Y-{j} | {i}) == d} if i in X else set()
                        for i in X | Y})
    nodes = {}
    paths = {}
    for y in sorted(Y):
        path, s = (), X | Y
        for _ in range(rng.randrange(1, 8)):
            choices = [p for p in nodes if p[:-1] == path and y in nodes[p]]
            if choices and rng.randrange(3):
                path = rng.choice(choices)
            else:
                path += (len(nodes),)
                nodes[path] = {z for z in s if rng.randrange(4)} | {y}
            s = nodes[path]
        paths[y] = [nodes[path[:j+1]] for j in range(len(path))]
    budget = sum(r(s)-len(s & X) for s in nodes.values())
    cost = {(x, y): sum(x not in s for s in paths[y]) for x in X for y in Y}
    best = min(sum(cost[e] for e in enumerate(p)) for p in permutations(sorted(Y))
               if all(a[y] >> x & 1 and (cost[x,y] or v[y] < v[x])
                      for x, y in enumerate(p)))
    assert best <= budget


def rounding(rng):
    # Internal nodes and leaves of a complete binary tree, root numbered 1.
    sizes = [0] + [rng.randrange(7) for _ in range(15)]
    m, q = sum(sizes), rng.randrange(1, 10)
    if not m:
        return
    end = [0]
    for i in range(1, 16):
        end.append(end[i//2]+q*sizes[i])
    masks = [set() for _ in sizes]
    for i in range(1, 16):
        j = i
        while j:
            masks[i].add(j)
            j //= 2
    total = [0]*16
    for u in range(m):
        count = [(b+u)//m - (end[i//2]+u)//m for i, b in enumerate(end)]
        total = [x+y for x, y in zip(total, count)]
        for x, y in product(masks, repeat=2):
            assert q*sum(sizes[i] for i in y-x) < m*(1+sum(count[i] for i in y-x))
    assert total == [q*w for w in sizes]


def grid(k, m):
    points = list(product(range(m), repeat=k))
    d = len(points)
    X = [1 << i for i in range(d)]
    Y = [x ^ (2**d-1) for x in X]
    assert d % 2 == 0 and rank(Y) == d
    for i in range(d):
        assert rank(X[:i]+X[i+1:]+[Y[i]]) == d-1
        assert rank(Y[:i]+Y[i+1:]+[X[i]]) == d-1
    for j, t in product(range(k), range(1, m)):
        ids = [i for i, p in enumerate(points) if p[j] < t]
        assert rank(v[i] for v in (X,Y) for i in ids) == len(ids)+1


if __name__ == "__main__":
    rng = Random(127904)
    for i in range(3000):
        trial(rng, 2+i % 5)
    for _ in range(100):
        rounding(rng)
    for k in (2, 3, 4):
        for m in (2, 4):
            grid(k, m)
    print("3000 forests, 100 rounded trees and 6 binary grids passed")
