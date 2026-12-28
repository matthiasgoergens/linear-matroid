"""Check exchange paths, half reservations and wrong masks on small binary matroids."""
from collections import Counter
from itertools import combinations, permutations, product
from check_half_elimination import independent


def families():
    types = set()
    for tail in product(range(8), repeat=3):
        for cols in set(permutations((1, 2, 4) + tail)):
            types.add(frozenset(sum(1 << i for i in t)
                                for t in combinations(range(6), 3)
                                if independent(cols[i] for i in t)))
    return types


def check():
    stats = Counter()
    labels = [1 << i for i in range(6)]
    sets = [[i for i in labels if i & s] for s in range(64)]
    for bases in families():
        stats['matroids'] += 1
        g = max(bases, key=lambda b: [bool(i & b) for i in labels])
        full = {i: 2 * bool(g & i) for i in labels}
        counts = {tuple(int(bool(i & u)) + int(bool(i & v)) for i in labels)
                  for u in bases for v in bases}
        errors = []
        for s in range(64):
            # The first copy of each hidden label precedes all exterior copies.
            def score(c):
                return ([c[j] >= 1 for j, i in enumerate(labels) if s & i],
                        [c[j] for j, i in enumerate(labels) if not s & i])
            got = max(counts, key=score)
            errors.append(sum(abs(got[j] - full[i]) for j, i in enumerate(labels)
                              if not s & i))
        for h in bases:
            d = g ^ h
            succ = {i: i for i in labels}
            for b in (g, h):
                for i in sets[b]:
                    for j in sets[63 ^ b]:
                        if b ^ i ^ j in bases:
                            succ[i] |= j
            for j in labels:
                for i in labels:
                    if succ[i] & j:
                        succ[i] |= succ[j]
            bad = [i | j for i in sets[g & h] for j in sets[succ[i] & ~d]
                   if i > j]
            k = min(c.bit_count() for c in range(64) if all(c & e for e in bad))
            assert (k == 0) == (errors[d] == 0)
            stats['basis pairs'] += 1
            stats['violations'] += bool(bad)
            for s in range(64):
                missed = (d & ~s).bit_count()
                budget = 4*k + (s ^ d).bit_count() + 2*missed
                assert errors[s] <= budget
                stats['mask checks'] += 1
    print(stats)


if __name__ == '__main__':
    check()
