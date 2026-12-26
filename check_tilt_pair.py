"""Check both feedback policies by exact summation on small binary matroids."""
from fractions import Fraction as F
from itertools import permutations, product, combinations_with_replacement

n = 4
E = range(n)
MASKS = list(product((0, 1), repeat=n))


def survival(cols, order, mask):
    span = {0}
    ans = [0]*n
    for i in order:
        ans[i] = int(cols[i] not in span)
        if mask[i]:
            span |= {x ^ cols[i] for x in span}
    return ans


def check(cols, orders, p, delta):
    a = 1/(2*p)
    q = {s: [F(sum(v), len(orders)) for v in zip(*(survival(cols, o, s) for o in orders))]
         for s in MASKS}
    k = sum(q[(1,)*n])
    weights = {s: p**sum(s)*(1-p)**(n-sum(s)) for s in MASKS}
    advantage = sum(weights[s]*sum(abs(y-F(1, 2)) for y in q[s]) for s in MASKS)
    total = 0
    for sign in [-1, 1]:
        score = cov = rank = 0
        for s in MASKS:
            flags = [(v > F(1, 2)) == (sign == 1) for v in q[s]]
            variable = [i for i in E if flags[i] and s[i] == (sign == -1)]
            rate = delta/(p if sign < 0 else 1-p)
            for flips in product((0, 1), repeat=len(variable)):
                t = list(s)
                for i, bit in zip(variable, flips):
                    t[i] ^= bit
                w = weights[s]*rate**sum(flips)*(1-rate)**(len(flips)-sum(flips))
                v = q[tuple(t)]
                score += w*(n-sum(v)-a*sum(t))
                rank += w*sum(t[i]*v[i] for i in E)
                cov += w*sum((p+sign*delta*flags[i])*v[i] for i in E)
        assert cov <= rank <= k
        total += (p+sign*delta)*score
    assert total >= p*n-2*k+delta*advantage-a*delta**2*n


if __name__ == '__main__':
    trials = 0
    perms = list(permutations(E))
    for cols in combinations_with_replacement(range(5), n):
        for orders in [perms[:1], perms, [perms[j] for j in (3, 4, 13, 22)]]:
            for p in [F(1, 4), F(1, 3), F(1, 2)]:
                check(cols, orders, p, p/2)
                trials += 1
    print(trials, "exact policy checks passed")
