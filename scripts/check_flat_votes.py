"""Check the top-two deletion rule on unrestricted full binary greedy orders."""
from itertools import combinations, permutations
from random import Random
from check_shift_pool import represent
from check_boundary import greedy


def check(m, rng):
    rows = list(range(m))
    optional = list(combinations(rows, 2))
    trials = 0
    for bits in range(1 << len(optional)):
        outgoing = {a: [(a, a)] for a in rows}
        for i, (a, b) in enumerate(optional):
            if bits >> i & 1:
                outgoing[a].append((a, b))
        edges, z, cols = represent(rows, outgoing)
        universe = rows + z + edges
        for _ in range(1 if m <= 2 else 40):
            rng.shuffle(universe)
            orders = permutations(universe) if m <= 2 else [universe]
            for order in orders:
                pos = {x: i for i, x in enumerate(order)}
                winners = greedy(cols, [], order)
                top = [sorted((a for a, c in edges if c == b),
                              key=pos.get, reverse=True)[:2] for b in rows]
                for mask in range(1 << m):
                    dropped = {a for a in rows if mask >> a & 1}
                    probes = {}
                    for b, preds in enumerate(top):
                        for a in preds:
                            if a not in dropped:
                                probes.setdefault(a, (a, b))
                                break
                    cheap = sum(pos[x] < pos[a] for a, x in probes.items())
                    assert cheap <= len(winners.intersection(edges))
                    assert len(probes)-cheap-len(dropped) <= len(winners.difference(edges))
                    trials += 1
    print(f'{m=} {trials=}')


if __name__ == '__main__':
    rng = Random(678)
    for m in range(2, 6):
        check(m, rng)
