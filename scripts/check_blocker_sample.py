"""Small two-sided sample pilots. Use exact sorting for the rank subroutine."""
from itertools import combinations, product
from random import Random


def subsets(xs):
    return [frozenset(c) for i in range(len(xs)+1) for c in combinations(xs, i)]


def basis(order, sets, sample):
    match = {}

    def augment(x, seen):
        for b in sample:
            if b not in seen and x in sets[b]:
                seen.add(b)
                if b not in match or augment(match[b], seen):
                    match[b] = x
                    return True
        return False

    for x in order:
        augment(x, set())
    return frozenset(match.values())


def check(m, s, a, rng):
    keys = frozenset(range(m))
    order = rng.sample(range(m), m)
    pos = [{x: i for i, x in enumerate(o)} for o in (order, order[::-1])]
    sample = frozenset(rng.sample(range(m), s))
    sets = [[{b} | {x for x in keys if rng.random() < .3}
             for b in keys] for _ in pos]
    W = [basis(p, N, sample) for p, N in zip(pos, sets)]

    def top(i, b, available):
        return min(sets[i][b] & available, key=pos[i].get, default=None)

    def pairs(D, Q, base):
        ans = {}
        for b in Q:
            x, y = [top(i, b, base[i]-D[i]) for i in range(2)]
            if x is not None and x == y:
                ans[b] = x
        return ans

    def cost(D):
        return sum(map(len, D))

    def score(D):
        return len(set(pairs(D, keys, [keys]*2).values()))-cost(D)

    records = []
    for D in product(*map(subsets, W)):
        valid = pairs(D, sample, W)
        for Q in subsets(valid):
            if len({valid[b] for b in Q}) == len(Q):
                records.append(([set(z) for z in D], {b: valid[b] for b in Q}))
    assert len(records) <= 2**(3*s)
    B = 2**a
    K = (2*m*B+3*s-1)//(3*s)
    mass = [1 << (2*m)]*len(records)
    for i, p in enumerate(pos):
        for x in keys-W[i]:
            # Earlier keys in this order are stronger. Test weakest first.
            buckets = {}
            for j, (_, rec) in enumerate(records):
                eligible = [y for b, y in rec.items() if x in sets[i][b]]
                if eligible:
                    buckets.setdefault(max(eligible, key=p.get), []).append(j)
            total, pending, w = sum(mass), [], 0
            for y in sorted(buckets, key=p.get, reverse=True):
                group = buckets[y]
                w += sum(mass[j] for j in group)
                if K*w < total:
                    pending += group
                elif p[x] < p[y]:
                    for j in pending+group:
                        records[j][0][i].add(x)
                        mass[j] //= 2
                    pending, w = [], 0
                else:
                    break
            for j in pending:
                records[j][0][i].add(x)
                mass[j] *= B
    for D, rec in records:
        assert rec.items() <= pairs(D, sample, [keys]*2).items()
    E, chosen = max(records, key=lambda z: len(z[1])-cost(z[0]))
    P = max(0, score(E))
    best = 0
    for D in product(subsets(keys), repeat=2):
        full = pairs(D, keys, [keys]*2)
        witness = {x: b for b, x in full.items()}
        h, d = len(witness), cost(D)
        best = max(best, h-d)
        t = s-len(sample.intersection(witness.values()))
        blocked = {b for y, b in witness.items() for i, p in enumerate(pos)
                   if any(p[x] < p[y] for x in (D[i]-E[i]) & sets[i][b])}
        assert s+cost(E) <= len(chosen)+t+2*d+(9*s+1+d)//a
        assert len(chosen)+len(sample & blocked) <= s+d
        assert h <= P+len(blocked)+2*cost(E)
    return P < best


if __name__ == '__main__':
    rng = Random(427)
    cases = [check(5, 3, a, rng) for a in (1, 4, 16) for _ in range(40)]
    print(len(cases), 'instances;', len(cases)*4**5, 'benchmarks;',
          sum(cases), 'returned scores below the global optimum')
