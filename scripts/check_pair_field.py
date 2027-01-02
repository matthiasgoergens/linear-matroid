"""One binary split per date, arbitrary prime-field symbols."""
from itertools import product
from random import Random
from pair_route import endpoints, pairs


def instance(k, p, rng):
    # Grow distinct prefix classes, splitting one and extending all
    # others consistently with normalization by the first nonzero.
    rows = [[]]
    for _ in range(k):
        j = rng.randrange(len(rows))
        for a, r in enumerate(rows):
            r.append(rng.randrange(p) if a else 0)
        r = rows[j].copy()
        r[-1] = (r[-1] + rng.randrange(1, p)) % p if j else 1
        rows.append(r)
    return rows


def check(k, p, rng):
    rows = instance(k, p, rng)
    columns = rng.sample(range(k), k)
    priority = {c: i for i, c in enumerate(columns)}
    def least(q):
        return [min(s, key=priority.get) for s in q]
    def greatest(q):
        return [max(s, key=priority.get) for s in q]
    def encode(r):
        return {c: r[i] for i, c in enumerate(columns)}
    raw = [tuple(rng.randrange(p) for _ in range(k)) for _ in range(14)]
    raw.extend(tuple((a-b) % p for a, b in zip(*rng.sample(rows, 2))) for _ in range(4))
    def normal(t):
        scale = pow(next((x for x in t if x), 1), -1, p)
        return tuple(x*scale % p for x in t)
    q = list(map(normal, raw))
    coeff = [(rng.randrange(1, p), rng.randrange(1, p)) for _ in q]
    args = list(map(encode, rows)), list(map(encode, q)), list(range(k)), least, greatest, rng, p
    fixed = pairs(*args, coeff)
    anypair = endpoints(*args)
    def score(t, a, b, f, g):
        return next((i for i in range(k) if
                     (rows[a][i]*f + rows[b][i]*g) % p != t[i]), k)
    for t, fg, ab, uv in zip(q, coeff, fixed, anypair, strict=True):
        assert score(t, *ab, *fg) == max(score(t, i, j, *fg)
                                        for i, j in product(range(k+1), repeat=2))
        def best(i, j):
            return max(score(t, i, j, f, g) for f, g in product(range(p), repeat=2))
        assert best(*uv) == max(best(i, j) for i in range(k+1) for j in range(i+1))


if __name__ == '__main__':
    rng = Random(3402)
    for p in (2, 3, 5, 7):
        for _ in range(100):
            check(rng.randrange(1, 11), p, rng)
        print('passed 100 tables over GF', p)
