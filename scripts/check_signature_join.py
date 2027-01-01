"""Compare each stage of signature merging with independent maximum matchings."""
from itertools import permutations
from random import Random
from check_chain_rivals import extension, rank


def maximum(X, Y, allowed):
    partner = {}

    def visit(x, seen):
        for y in Y:
            if y in seen or (x, y) not in allowed:
                continue
            seen.add(y)
            if y not in partner or visit(partner[y], seen):
                partner[y] = x
                return True
        return False

    for x in X:
        visit(x, set())
    return {(x, y) for y, x in partner.items()}


def trial(rng, d):
    X, Y = set(range(d)), set(range(d, 2*d))
    a = [1 << i for i in range(d)] * 2
    for _ in range(4*d):
        i, j = rng.sample(sorted(Y), 2)
        a[i] ^= a[j]

    def r(s):
        return rank(a[i] for i in s)

    def order(S):
        return extension(rng, {i: {j for j in S if i not in S and r(S-{j}|{i}) == d}
                               for i in X|Y})

    u, v = order(X), order(Y)
    cuts = [set(rng.sample(sorted(X|Y), rng.randrange(2*d+1))) for _ in range(rng.randrange(1, 7))]
    allowed = {(x, y) for x in X for y in Y
               if (u[x] < u[y]) != (v[x] < v[y])
               or any((x in s) != (y in s) for s in cuts)}
    records = []

    def join(S, j):
        rows, cols = S & X, S & Y
        best = maximum(rows, cols, allowed)
        records.append((S, j, len(best)))
        if j == len(cuts):
            return best
        A = S & cuts[j]
        pairs = join(A, j+1) | join(S-A, j+1)
        while True:
            left = rows - {x for x, _ in pairs}
            right = cols - {y for _, y in pairs}
            if not left or not right:
                break
            direct = next(((x, y) for x in left for y in right if (x in A) != (y in A)), None)
            if direct:
                pairs.add(direct)
                continue
            x, y = next(iter(left)), next(iter(right))
            victim = next(((z, w) for z, w in pairs if (z in A) == (w in A) != (x in A)), None)
            if not victim:
                break
            z, w = victim
            pairs.remove(victim)
            pairs.update(((x, w), (z, y)))
        assert len(pairs) == len(best) and pairs <= allowed
        return pairs

    ans = join(X|Y, 0)
    assert len(ans) == d
    for j in range(len(cuts)+1):
        inside = sum(m for _, level, m in records if level == j)
        split = sum(any((x in s) != (y in s) for s in cuts[:j]) for x, y in ans)
        slack = sum(2*r(s)-len(s) for s in cuts[:j])
        assert split <= 2*(d-inside) <= 2*slack


def grid(order, d):
    pos = {x: i for i, x in enumerate(order)}
    small, large = zip(*(sorted([i, i+d], key=pos.get) for i in range(d)))
    last = max(small, key=pos.get)
    extra = min(large, key=pos.get)
    if pos[extra] < pos[last] or sum(i >= d for i in small) % 2:
        return (set(small)-{last}) | {extra}
    return set(small)


def check_grid(order, d):
    a = [1 << i for i in range(d)]
    a += [x ^ (2**d-1) for x in a]
    winners = set()
    for i in order:
        if rank(a[x] for x in winners | {i}) > len(winners):
            winners.add(i)
    assert grid(order, d) == winners


if __name__ == "__main__":
    rng = Random(761)
    for t in range(2000):
        trial(rng, 2+t % 10)
    for w in permutations(range(8)):
        check_grid(w, 4)
    for t in range(1000):
        d = 2+2*(t % 12)
        check_grid(rng.sample(range(2*d), 2*d), d)
    print("2000 hierarchies and 41320 binary grid orders passed")
