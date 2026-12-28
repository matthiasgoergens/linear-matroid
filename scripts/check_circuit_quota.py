"""Check every possible greedy marginal for every normalised quota vector."""
from itertools import product
from random import Random
from check_pair_tower import E, SUB, families
from circuit_quota import largest


def run():
    rng = Random(14)
    cases = vectors = 0
    for bases in families():
        rank = {s: max(len(s & b) for b in bases) for s in SUB}
        circuits = [s for s in SUB if rank[s] < len(s)
                    and all(rank[s-{x}] == len(s)-1 for x in s)]
        lost = [(s-{x}, s) for s in SUB for x in s if rank[s] == rank[s-{x}]]
        labels = rng.sample(sorted(E), len(E))
        for cuts in [(0, 6), (0, 2, 4, 6), tuple(range(7))]:
            groups = [labels[i:j] for i, j in zip(cuts, cuts[1:])]
            q = largest(groups, circuits)
            outside = {s: [len(s-set(labels[:i])) for i in cuts] for s in SUB}
            for steps in product(*(range(len(g)+1) for g in groups)):
                t = [0]
                for d in steps:
                    t.append(t[-1]+d)
                projected = {s: min(a+b for a, b in zip(t, v)) for s, v in outside.items()}
                safe = all(projected[u] == projected[v] for u, v in lost)
                if safe:
                    assert all(a <= b for a, b in zip(t, q))
                if t == q:
                    assert safe
                vectors += 1
            assert q[0] == 0 and all(0 <= q[i+1]-q[i] <= len(g)
                                     for i, g in enumerate(groups))
            cases += 1
    print(cases, 'chains,', vectors, 'quota vectors')


if __name__ == '__main__':
    run()
