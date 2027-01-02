"""Compare every budget with direct triangular prefix expansion."""
from random import Random
from check_pair_field import instance
from sparse_route import sparse


def check(n, rng, p):
    dates = rng.sample(range(n), n)
    def least(q):
        return [min(s, key=dates.index) for s in q]
    def greatest(q):
        return [max(s, key=dates.index) for s in q]
    def encode(v):
        return dict(zip(dates, v, strict=True))
    rows = list(map(encode, instance(n, p, rng)))
    targets = [encode([rng.randrange(p) for _ in dates]) for _ in range(12)]
    targets.extend(rows)
    expected = []
    for t in targets:
        totals = {(): 0}
        costs = [0]
        for i, j in enumerate(dates):
            groups = {}
            for x in rows:
                groups.setdefault(tuple(x[d] for d in dates[:i]), set()).add(x[j])
            c, = [a for a, b in groups.items() if len(b) == 2]
            a, b = groups.pop(c)
            new = {x+(v,): totals[x] for x, vs in groups.items() for v in vs}
            delta = t[j]-sum(x[-1]*f for x, f in new.items())
            new[c+(a,)] = (delta-b*totals[c])*pow(a-b, -1, p) % p
            new[c+(b,)] = (totals[c]-new[c+(a,)]) % p
            totals = new
            costs.append(sum(bool(f) and any(x) for x, f in new.items()))
        expected.append(costs)
    for k in range(1, min(n, 5 if n <= 8 else 4)+1):
        got = sparse(rows, targets, set(dates), k, least, greatest, rng, p)
        for a, t, costs in zip(got, targets, expected, strict=True):
            assert len(a) <= k
            score = next((i for i, j in enumerate(dates)
                          if (t[j]-sum(f*rows[x][j] for x, f in a)) % p), n)
            assert score == max(i for i, c in enumerate(costs) if c <= k)


if __name__ == '__main__':
    rng = Random(113)
    for p in (2, 3, 7, 101):
        for _ in range(40):
            check(rng.randrange(1, 19), rng, p)
        print('passed 40 tables over GF', p)
