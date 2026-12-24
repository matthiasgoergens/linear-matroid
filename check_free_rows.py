"""Enumerate every release set for small random binary matroids."""
from random import Random
from check_boundary import greedy


def check(cols, order, c, d):
    n = len(cols)
    E = set(range(n))
    B = greedy(cols, (), range(n))
    X = E - B
    sample = [set(i for i in E if mask >> i & 1) for mask in range(1 << n)]
    opt = [(B-S) | greedy(cols, B-S, (x for x in order if x in S)) for S in sample]
    error = rows = cols_hit = edges = 0
    for mask, S in enumerate(sample):
        F = opt[mask]
        improvement = {(b, x) for b in F for x in E-F
                       if order.index(x) < order.index(b)
                       and greedy(cols, F-{b}, [x])}
        changed = {x for x in E if opt[mask | (1 << x)] != F}
        assert changed == {x for b, x in improvement if b in S} | {
            b for b, x in improvement if x in S}
        R = (B & F) - changed
        H = X & changed
        left = {(b, x) for b, x in improvement if b in R and x not in H}
        for b, x in left:
            assert x in X and b not in S and x not in S
            assert {y for y, z in improvement if z == x and y in S | {b}} == {b}
        mass = c ** len(B-S) * d ** len(X-S)
        error += mass * len(F-B)
        rows += mass * len(B & changed)
        cols_hit += mass * len(H)
        edges += mass * len(left)
    assert rows == c * error
    assert cols_hit == d * error
    assert edges <= c * cols_hit
    return len(sample)


if __name__ == '__main__':
    rng = Random(871)
    total = 0
    for n in range(1, 11):
        for _ in range(80):
            cols = [rng.randrange(1 << (1+n//2)) for _ in range(n)]
            total += check(cols, rng.sample(range(n), n), rng.randrange(1, 12), rng.randrange(12))
    print(f'Checked {total} release sets on 800 binary instances')
