"""Check the deadline certificate against greedy on binary [I | A].

Sorting and direct rank calls here are an oracle for the argument,
not an implementation of the linear-comparison solver.
"""
from itertools import permutations, product
from random import Random


def greedy(a, order):
    pivots, result = {}, set()
    for j in order:
        x = a[j]
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                result.add(j)
                break
            x ^= pivots[k]
    return result


def check(a, r, order):
    rows = set(range(r))
    out = set(range(r, len(a)))
    price = {x: i for i, x in enumerate(order)}
    w = price.copy()
    for x in rows:
        active = [y for y in order if y in out and a[y] >> x & 1
                  and price[y] < price[x]]
        if len(active) >= 3:
            w[x] = price[active[2]]
    g = greedy(a, order)
    early = greedy(a, sorted(order, key=lambda z: (w[z], z in out, z)))
    late = greedy(a, sorted(order, key=lambda z: (w[z], z in rows, z)))
    found = early & out
    for y in out - early:
        if any(w[x] == w[y] and len(greedy(a, early - {x} | {y})) == r
               for x in early):
            found.add(y)
    assert found == late & out and found <= g
    # Match every missed outsider to a different promoted row at G.
    used = {}

    def augment(y, seen):
        for x in rows - g:
            if x in seen or w[x] >= price[y] or len(greedy(a, g - {y} | {x})) < r:
                continue
            seen.add(x)
            if x not in used or augment(used[x], seen):
                used[x] = y
                return True
        return False

    for y in g & out - found:
        assert augment(y, set())
    return len(found - early), len(used)


def run(inputs):
    total = recovered = missed = 0
    for a, r, order in inputs:
        extra, loss = check(a, r, order)
        total += 1
        recovered += extra
        missed += loss
    print(total, 'cases,', recovered, 'recovered by ties,', missed, 'missed')


def samples():
    rng = Random(989)
    for _ in range(10000):
        r = rng.randrange(3, 10)
        n = r + rng.randrange(3, 10)
        a = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(n-r)]
        yield a, r, rng.sample(range(n), n)


if __name__ == '__main__':
    run(((1, 2) + a, 2, order) for a in product(range(4), repeat=3)
        for order in permutations(range(5)))
    run(samples())
