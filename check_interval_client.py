"""Check arbitrary adaptive slot clients against the weighted simulator."""
from itertools import product
from random import Random


def client(rng, m, n, depth):
    if not depth:
        return None
    return (rng.randrange(m), rng.randint(1, n),
            *(client(rng, m, n, depth-1) for _ in range(2)))


def record(tree, x, n):
    lo, hi = [0]*len(x), [n]*len(x)
    while tree:
        y, t, no, yes = tree
        if x[y] < t:
            hi[y] = min(hi[y], t-1)
            tree = yes
        else:
            lo[y] = max(lo[y], t)
            tree = no
    return tuple(zip(lo, hi))


def simulate(tree, x, n, menu):
    truth = record(tree, x, n)
    lo, hi = [0]*len(x), [n]*len(x)
    weights = {r: w << (2*len(x)) for r, w in menu.items()}
    total = sum(weights.values())
    paid = retries = 0
    discounts = set()
    while tree:
        y, t, no, yes = tree
        while lo[y] < t <= hi[y]:
            weights = {r: w for r, w in weights.items()
                       if not r[y][0] < t <= r[y][1]}
            W = sum(weights.values())
            reverse = 2*sum(w for r, w in weights.items() if r[y][0] >= t) < W
            cut = n+1-t if reverse else t
            ends = {r: n-r[y][1] if reverse else r[y][0] for r in weights}
            s = max(j for j in range(cut, n+1)
                    if 3*sum(w for r, w in weights.items() if ends[r] >= j) >= W)
            probe = n+1-s if reverse else s
            assert lo[y] < probe <= hi[y]
            paid += 1
            if x[y] >= probe:
                lo[y] = probe
            else:
                hi[y] = probe-1
            for r in list(weights):
                a, b = r[y]
                if a > hi[y] or b < lo[y]:
                    del weights[r]
                elif (n-x[y] if reverse else x[y]) >= s and ends[r] <= s:
                    assert ends[r] >= cut and (r, y, reverse) not in discounts
                    discounts.add((r, y, reverse))
                    assert weights[r] % 2 == 0
                    weights[r] //= 2
            assert truth in weights and 3*sum(weights.values()) <= 2*W
            retries += lo[y] < t <= hi[y]
        assert (hi[y] < t) == (x[y] < t)
        tree = yes if hi[y] < t else no
    assert 3**paid * menu[truth] <= 2**paid * total
    return retries


if __name__ == '__main__':
    rng = Random(201)
    count = retries = 0
    for m, n in [(1, 23), (2, 7), (3, 4)]:
        inputs = list(product(range(n+1), repeat=m))
        for _ in range(60):
            tree = client(rng, m, n, 8)
            menu = {record(tree, x, n): rng.randint(1, 1000) for x in inputs}
            for x in inputs:
                retries += simulate(tree, x, n, menu)
                count += 1
    assert retries
    print(count, 'runs;', retries, 'retries')
