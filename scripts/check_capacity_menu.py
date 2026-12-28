"""Exhaust the star packing and sample inequalities on K_{4,3} and K_{6,2}.

Run with python3 -B scripts/check_capacity_menu.py. Each column is a row bit mask.
All ordered draws are covered, including repeated columns. At capacity one
this checks disjoint triples. Higher capacities check a collision variant.
The second shape permits disjoint triples, the first permits triple collisions.
"""

from functools import lru_cache
from itertools import combinations, product


@lru_cache(None)
def unreported(column):
    """All remainders after recording any zero, one or two incident edges."""
    return tuple(column ^ record for record in range(column + 1)
                 if record & column == record and record.bit_count() <= 2)


@lru_cache(None)
def unions(columns):
    """Distinct unions over the full Cartesian product of legal records."""
    if not columns:
        return frozenset([0])
    return frozenset(old | new for old in unions(columns[:-1])
                     for new in unreported(columns[-1]))


def check(rows, cols):
    bits = tuple(1 << i for i in range(rows))
    subsets = range(1 << rows)
    choices = [tuple(t for t in subsets if t.bit_count() == 3 and t & c == t)
               or (0,) for c in subsets]
    masks = tuple(tuple(i for i in range(cols) if mask >> i & 1)
                  for mask in range(1 << cols))
    selections = [(sample, keep) for sample in masks for keep in masks
                  if set(keep) <= set(sample)]

    def pack(graph, cap, stars=()):
        loads = [sum(bool(star & row) for star in stars) for row in bits]
        saturated = sum(row for row, load in zip(bits, loads) if load == cap)
        if len(stars) < cols:
            for triple in choices[graph[len(stars)] & ~saturated]:
                yield from pack(graph, cap, stars + (triple,))
            return

        count = sum(map(bool, stars))
        if max(loads) > cap or saturated.bit_count() * cap > 3 * count:
            raise AssertionError(('capacity', graph, cap, stars))
        if any(not star and (c & ~saturated).bit_count() > 2
               for star, c in zip(stars, graph)):
            raise AssertionError(('residual degree', graph, cap, stars))
        yield stars

    cases = 0
    for graph in product(subsets, repeat=cols):
        # Capacity greater than the column count never saturates a row.
        for cap in range(1, cols + 2):
            for stars in pack(graph, cap):
                for sample, keep in selections:
                    collisions = sum(bool(stars[i] & stars[j])
                                     for i, j in combinations(sample, 2))
                    lower = sum(bool(stars[i]) for i in keep) - collisions
                    possible = unions(tuple(graph[i] for i in keep))
                    if min(map(int.bit_count, possible)) < lower:
                        raise AssertionError(('sample', graph, cap, stars,
                                              sample, keep, lower, possible))
                    if cap == 1:
                        # A state can ignore a common set of exceptional rows.
                        for ignored in subsets:
                            if any((active & ~ignored).bit_count() + ignored.bit_count()
                                   < lower for active in possible):
                                raise AssertionError(('ignored', stars, keep, ignored))
                    cases += 1
    print(f'K_{{{rows},{cols}}} passed {cases:,} graph, capacity, packing, '
          'sample and mask combinations with all legal records.')


if __name__ == '__main__':
    check(4, 3)
    check(6, 2)
