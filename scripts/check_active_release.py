"""Check adaptive residuals and overlapping groups using direct greedy scans."""
from itertools import product
from random import Random

from check_batch_repair import scan
from check_pair_tower import E, SUB, families


def check(rank, basis, order, rng):
    free = {s: scan(rank, basis-s, order) for s in SUB if s <= basis}
    for s, wins in free.items():
        assert len(wins) == len(s)
        for j in free:
            # Restore all rows outside S, including previously inactive ones.
            rest = scan(rank, wins | (basis-s-j), order)
            assert not wins & rest
            assert wins | rest == free[s | j]
    active = rng.choice(list(free))
    pilot = rng.choice(list(free)) & active
    red = rng.choice(list(free)) & active
    children = [pilot | red, pilot | (active-red)]
    assert sum(len(free[s]-free[pilot]) for s in children) == len(active-pilot)

    # Arbitrary overlap and repetition. Count every released row once per
    # group containing it, then remove the incidences paid for by the pilot.
    groups = [rng.choice(list(free)) for _ in range(6)]
    colours = [rng.randrange(4) for _ in groups]
    pilot = set().union(*(g for g in groups if rng.randrange(5) == 0))
    total = 0
    for c in range(4):
        subset = [g for g, i in zip(groups, colours) if i == c]
        ans = free[frozenset(pilot.union(*subset))]
        for g in subset:
            assert free[g | pilot] <= ans
        total += len(ans-free[frozenset(pilot)])
    assert total <= sum(len(g-pilot) for g in groups)


def blocks():
    # Three colours suffice to realise every partition in a three-row block.
    basis = frozenset(range(3))
    for state in product(range(4), repeat=3):
        sets = [{i for i in basis if state[i] in (0, c)} for c in (1, 2, 3)]
        for order in (list(range(6)), [3, 4, 5, 0, 1, 2], [5, 1, 3, 2, 4, 0]):
            def rank(s):
                return min(len(s), 3)
            s = next(s for s in sets if scan(rank, basis-s, order))
            winners = scan(rank, basis-s, order)
            assert len(basis-s) <= 2
            assert winners | scan(rank, winners, order) == set(order[:3])


if __name__ == '__main__':
    rng = Random(600)
    blocks()
    for count, bases in enumerate(families(), 1):
        table = {s: max(len(s & b) for b in bases) for s in SUB}
        check(lambda s: table[frozenset(s)], rng.choice(bases), rng.sample(sorted(E), len(E)), rng)
    print(count, 'rank-three families passed residual, group and frontier checks')
