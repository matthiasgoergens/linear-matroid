"""Small deterministic checks of the Gram peeling lemma and moving rows."""
from math import dist, exp, log, sqrt
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def check(points, frac, eps):
    n = len(points)
    gram = [[dot(x, y) for y in points] for x in points]
    distances = [[dist(x, y) for y in gram] for x in gram]
    u = sorted(d for row in distances for d in row)[int(n*n*frac)]
    adj = [{j for j in range(n) if d[j] <= u} for d in distances]
    remaining = set(range(n))
    bad = set()
    rho = (1+eps)**(-.25)
    radii = []
    while remaining:
        balls = {i: {i} for i in remaining}
        r = 0
        while True:
            bigger = {i: remaining.intersection(set.union(*(adj[j] for j in b)))
                      for i, b in balls.items()}
            root = next((i for i in balls if len(bigger[i]) <= (1+eps)*len(balls[i])), None)
            if root is not None:
                break
            balls = bigger
            r += 1
        radii.append(r)
        block = balls[root]
        assert all(len(b) >= (1+eps)**r-1e-10 for b in balls.values())
        for i in block:
            for j in block:
                # Test the unrelaxed bound before the geometric sum.
                steps = sum(sqrt(2*(2*k+1))*rho**k for k in range(r))
                bound = (2*steps + sqrt(8*r)*rho**r)*sqrt(u)
                assert dist(points[i], points[j]) <= bound + 1e-9
        bad.update(bigger[root]-block)
        remaining -= bigger[root]
        assert all(adj[i].isdisjoint(remaining) for i in block)
    assert len(bad) <= eps*(n-len(bad))+1e-9
    return max(radii)


def variance(x):
    p = 1/(1+exp(-x))
    return p*(1-p)


if __name__ == '__main__':
    rng = Random(47)
    radii = []
    for _ in range(60):
        pts = [[rng.gauss(0, 1) for _ in range(5)] for _ in range(40)]
        for frac in (.05, .1, .25):
            radii.append(check(pts, frac, .25))
    radii.append(check([[i] for i in range(128)], .025, .1))
    print(len(radii), 'instances, maximum peeling radius', max(radii))
    for m in (256, 65536, 2**32):
        dv = 1/log(m)
        moves = []
        for _ in range(5000):
            # Condition on X=1. Symmetry gives the same absolute motion for X=0.
            x = .5+rng.gauss(0, 1)
            y = x+dv/2+rng.gauss(0, sqrt(dv))
            moves.append(sqrt(m)*abs(variance(x)-variance(y)))
        print(m, 'median row movement', sorted(moves)[2500])
