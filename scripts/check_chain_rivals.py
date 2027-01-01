"""Check inversion matchings against every prefix of a common extension."""
from itertools import permutations
from random import Random


def rank(values):
    rows = {}
    for v in values:
        while v:
            h = v.bit_length()
            if h not in rows:
                rows[h] = v
                break
            v ^= rows[h]
    return len(rows)


def extension(rng, req):
    pos = {}
    while len(pos) < len(req):
        x = rng.choice([i for i in req if i not in pos and req[i] <= pos.keys()])
        pos[x] = len(pos)
    return pos


def trial(rng, d):
    X, Y = set(range(d)), set(range(d, 2*d))
    a = [1 << i for i in X] * 2
    for _ in range(5*d):
        i, j = rng.sample(sorted(Y), 2)
        a[i] ^= a[j]

    def r(s):
        return rank(a[i] for i in s)

    def edges(b, c):
        return {(i, j) for i in b for j in c if r(b - {i} | {j}) == d}

    f, g = edges(X, Y), edges(Y, X)
    u, v = [extension(rng, {i: {h for h, j in e if j == i} for i in X | Y})
            for e in (f, g)]
    w = extension(rng, {i: {j for j in X | Y if u[j] < u[i] and v[j] < v[i]}
                        for i in X | Y})
    cuts = [{i for i in w if w[i] < k} for k in range(1, 2*d)]
    slack = [2*r(s)-len(s) for s in cuts]
    single = [False]*len(cuts)
    both = one = False
    for p in permutations(sorted(Y)):
        pairs = list(enumerate(p))
        if any(u[i] > u[j] or v[i] < v[j] for i, j in pairs):
            continue
        if not all((i, j) in f or (j, i) in g for i, j in pairs):
            continue
        costs = [sum((i in s) != (j in s) for i, j in pairs) for s in cuts]
        both |= costs == slack
        if all(e in f for e in pairs):
            one |= all(c <= s for c, s in zip(costs, slack))
            single = [b or c <= s for b, c, s in zip(single, costs, slack)]
    assert both and all(single), (a, list(u), list(v), list(w))
    if not one:
        return a, list(u), list(v), list(w)


if __name__ == "__main__":
    rng = Random(10237)
    failures = 0
    for t in range(5000):
        example = trial(rng, 2+t % 5)
        if example:
            if not failures:
                print("First fixed-shore chain failure", example)
            failures += 1
    print("5000 trials passed. Fixed-shore chain failures:", failures)
