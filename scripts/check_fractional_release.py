"""Test hidden contractions, pair charges, and the residual rank formula."""
from random import Random

from check_short_release import span, subsets


def check(cols, order, r):
    rows = frozenset(range(r))
    outside = frozenset(range(r, len(cols)))
    masks = subsets(rows)
    # p = 1/3, common denominator 3**r
    mass = {s: 2**(r-len(s)) for s in masks}

    def release(t, marked):
        space = span(cols[i] for i in (rows-t) | marked)
        residual = len(space).bit_length() - 1 - (r-len(t))
        result = set()
        for i in order:
            if cols[i] not in space:
                result.add(i)
                space |= {v ^ cols[i] for v in space}
        assert len(result) == len(t) - residual
        return result, residual

    free = {s: release(s, set())[0] for s in masks}
    small = [a for a in masks if len(a) <= 2]
    reports = {s: set.union(*(free[s | a] for a in small)) for s in masks}
    output = sum(mass[s]*len(reports[s]) for s in masks)
    for marked in subsets(outside):
        projected = {t: release(t, marked) for t in masks}
        for x in masks:
            degree = max([1] + [sum(bool(cols[j] & (1 << i)) and
                                    order.index(j) < order.index(i) for i in x)
                                for j in outside-marked])
            wins = {s: projected[s & x][0] for s in masks}
            assert all(wins[s] <= free[s] for s in masks)
            occupied = sum(mass[s]*projected[s & x][1] for s in masks)
            assert degree*output >= len(x)*3**r - 3*occupied
            for y in projected[x][0]:
                h = sum(mass[s] for s in masks if y in reports[s])
                for a in small:
                    joint = sum(mass[s] for s in masks if a <= s and y in wins[s])
                    assert joint*3**len(a) <= h


if __name__ == '__main__':
    rng = Random(107)
    for rank in (3, 4):
        for _ in range(50):
            check([1 << i for i in range(rank)] + rng.choices(range(2**rank), k=rank),
                  rng.sample(range(2*rank), 2*rank), rank)
    print("All mark sets on 100 seeded binary inputs passed")
