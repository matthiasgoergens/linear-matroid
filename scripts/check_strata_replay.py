"""Small checks of sampling charges and merging. Uses exact integer masses."""
from itertools import permutations, product
from random import Random

rng = Random(8944)


def merge(parts):
    i = 1
    while i + 1 < len(parts):
        if parts[i] + parts[i+1] <= 4*parts[i-1]:
            parts[i:i+2] = [parts[i]+parts[i+1]]
            i = max(1, i-1)
        else:
            i += 1
    return parts


def check_merge():
    parts = []
    for _ in range(10000):
        left = batch = rng.randrange(1, 5000)
        new = []
        while left:
            size = min(left, 1 << len(new))
            new.append(size)
            left -= size
        total = sum(parts) + batch
        parts = merge(new + parts)
        assert sum(parts) == total and parts[0] == 1
        assert all(y <= 4*x for x, y in zip(parts, parts[1:]))
        assert all(y + z > 4*x for x, y, z in zip(parts, parts[1:], parts[2:]))
        assert len(parts) <= 2*total.bit_length()+1


def solve(p, col):
    span, result = {0}, set()
    for i in p:
        if col[i] not in span:
            result.add(i)
            span |= {v ^ col[i] for v in span}
    return result


def check_charge():
    # Each packet is also a piece. The actual order is 0,...,5.
    # Use an arbitrary subset of cross-packet arcs and propagate clocks.
    X = range(6)
    all_orders = list(permutations(X))
    counts = [0, 0, 0]
    for trial in range(240):
        col = [rng.randrange(1, 8) for i in X]
        pred = [{i} | {j for j in range(i) if rng.random() < .3} for i in X]
        for i in X:
            pred[i] = set.union(*(pred[j] for j in pred[i]))
        packets = [list(X)[i::2] for i in range(2)]
        ids = rng.choice([p for p in all_orders if all(
            p.index(j) <= p.index(i) for i in X for j in pred[i])])
        pools = [set.union(*(set(range(j % 2, j+1, 2)) for j in pred[i])) for i in X]
        fine = {i for i in X if rng.random() < .7} | {4, 5}

        def clock(S):
            t = [max(S & pool, default=-1) for pool in pools]
            order = sorted(ids, key=t.__getitem__)
            return t, solve(order, col)

        f, old = clock(fine)
        for d in (2, 5):
            bad = inv = 0
            for bits in product((0, 1), repeat=len(fine)):
                S = {i for i, b in zip(sorted(fine), bits) if b}
                if d == 2 and any(not S.intersection(g) for g in packets):
                    continue
                mass = (d-1)**(len(fine)-len(S))
                t, new = clock(S)
                counts[0] += 1
                for g in packets:
                    for x, y in zip(g, g[1:]):
                        if x not in new and y in new and t[x] < t[y]:
                            inv += mass
                        if x not in old and y in new and f[x] < t[y]:
                            bad += mass
                            z = max(fine & pools[x], default=-1)
                            s, changed = clock(S | ({z} if z >= 0 else set()))
                            assert x not in changed and y in changed and s[x] < s[y]
                            counts[1] += 1
                            counts[2] += x in new
            assert bad <= d * inv
    assert all(counts)
    print("outcomes, bad pairs, restorations changing target:", counts)


if __name__ == '__main__':
    check_merge()
    check_charge()
