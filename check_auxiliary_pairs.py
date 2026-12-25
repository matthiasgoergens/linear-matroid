"""Check downsets, disjoint auxiliary queries and a common predictor."""
from itertools import combinations, permutations, product


def matchings(edges):
    yield ()
    for i, (x, y) in enumerate(edges):
        rest = [e for e in edges[i+1:] if x not in e and y not in e]
        for tail in matchings(rest):
            yield ((x, y),) + tail


def check(n):
    # Relabel so P is increasing. Enumerate all disjoint quota-one
    # families, including incomplete matchings (other labels are loops).
    keys = range(n)
    families = list(matchings(list(combinations(keys, 2))))
    tests = 0
    for q in permutations(keys):
        inv = [(i, j) for i, j in combinations(keys, 2) if q.index(i) > q.index(j)]
        ideals = [s for s in product((0, 1), repeat=n)
                  if all(s[i] >= s[j] for i, j in inv)]

        def delta(pairs):
            d = [0]*n
            for i, j in pairs:
                if (i, j) in inv:
                    d[i] += 1
                    d[j] -= 1
            return tuple(d)

        ds = {delta(f) for f in families}
        for d in ds:
            best = max(sum(a*b for a, b in zip(d, s)) for s in ideals)
            aug = max(matchings([(i, j) for i, j in inv if d[i] < 0 < d[j]]), key=len)
            assert best == d.count(1) - len(aug)
            assert 2*best == min(sum(abs(a+b) for a, b in zip(d, e)) for e in ds)
            z = [a+b for a, b in zip(d, delta(aug))]
            assert sum(max(v, 0) for v in z) == sum(max(-v, 0) for v in z) == best
            tests += 1
    return tests


if __name__ == "__main__":
    print(sum(check(n) for n in range(1, 7)), "order/difference cases")
