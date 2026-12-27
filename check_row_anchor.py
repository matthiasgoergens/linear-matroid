"""Check lifting and the sample bill on small arbitrary cover graphs."""
from itertools import product


def subsets(s):
    x = s
    while True:
        yield x
        if not x:
            break
        x = (x-1) & s


def union(xs):
    r = 0
    for x in xs:
        r |= x
    return r


def check(neighbours):
    # Three right leaves and one optional right blocker.
    costs = [z.bit_count() + sum(bool(u & ~z) for u in neighbours) for z in range(16)]
    value, best = [], []
    for d in range(8):
        p = min(costs[z] for z in range(16) if d & ~z == 0)
        value.append(p)
        best.append(union(z for z in range(16) if d & ~z == 0 and costs[z] == p))
        assert costs[best[-1]] == p
    # Try every spanning report for each demand, including over an anchor.
    checks = 0
    for a, b, c in product(range(8), repeat=3):
        full = a | b | c
        for p in subsets(a):
            if value[p] != value[a]:
                continue
            for u in subsets(b):
                if value[p | u] != value[p | b]:
                    continue
                for v in subsets(c):
                    if value[p | v] != value[p | c]:
                        continue
                    assert best[p | u | v] == best[full]
                    checks += 1
        rows = [a,b,c]
        f = [value[union(r for i,r in enumerate(rows) if s >> i & 1)]
             for s in range(8)]
        bill = sum(f[s | (1 << i)] - f[s] for s in range(8) for i in range(3))
        assert bill <= sum(x - f[0] for x in f)
        score = [s.bit_count() - f[s] for s in range(8)]
        for w in range(8):
            # Best of three complementary single-block anchors.
            optimum = max(score[s] for s in range(1,8))
            penalties = sorted(max(0, score[w]-score[w | (1 << i)]) for i in range(3))
            for d in range(3):
                assert (3-d)*(score[w]-optimum) <= sum(penalties[:3-d])
    return checks


if __name__ == '__main__':
    print(sum(check(ns) for ns in product(range(16), repeat=2)), "lifts passed")
