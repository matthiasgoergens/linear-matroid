"""Check representative dropping against integral and fractional row covers."""
from collections import Counter
from random import Random

from check_collision_wave import instance, partitions


def walk(rows, F, pick):
    D = frozenset()
    while D != rows:
        noms = {i: next(iter(F(D | {i}) - F(D))) for i in rows - D}
        pivots = {pick([i for i, y in noms.items() if y == x]) for x in set(noms.values())}
        assert F(D | pivots) == F(D) | set(noms.values())
        yield D, noms, pivots
        D |= pivots


def check(groups, d, rows, F, history):
    assert all(sum(i in p for p in groups) == d for i in rows)
    load = Counter(x for p in groups for x in F(p))
    err = 0
    gaps = [len(p)-len({history[0][1][i] for i in p}) for p in groups]
    for j, (D, noms, pivots) in enumerate(history):
        left = F(rows) - F(D)
        budget = sum(max(0, d-load[x]) for x in left)
        err += budget
        charge = sum(len({noms[i] for i in p-D}) for p in groups) - d*len(pivots)
        assert 0 <= charge <= budget
        assert d*(len(left)-len(pivots)) <= sum(max(0, k-j) for k in gaps)+err


def main():
    rng = Random(60591)
    checks = 0
    for r in range(2, 8):
        parts = list(partitions(r))
        for _ in range(14):
            cols = [1 << j for j in range(r)] + [rng.randrange(1, 2**r) for _ in range(r)]
            order = list(range(2*r))
            rng.shuffle(order)
            rows, F, _ = instance(r, cols, order)
            history = list(walk(rows, F, rng.choice))
            for p in parts:
                check(p, 1, rows, F, history)
                check(p+rng.choice(parts), 2, rows, F, history)
                checks += 2*len(history)
            for d in range(2, r):
                cycle = rng.sample(range(r), r)
                groups = [frozenset((cycle+cycle)[i:i+d]) for i in range(r)]
                check(groups, d, rows, F, history)
                checks += len(history)
    print(checks, "round/cover combinations")
    for k in range(1, 10):
        r = 2*k
        cols = [1 << j for j in range(r)] + [(1 << r)-1]
        rows, F, _ = instance(r, cols, [r, *range(r)])
        history = list(walk(rows, F, min))
        groups = [frozenset(range(k)), frozenset(range(k, r))]
        check(groups, 1, rows, F, history)
        assert len(history[k][0]) == k
        assert len(list(walk(rows, F, max))) == 2
        assert len(F(groups[0]) & F(groups[1])) == 1
    print("sharp two-group examples, k = 1 to 9")


if __name__ == "__main__":
    main()
