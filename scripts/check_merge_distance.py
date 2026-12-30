"""Compare direct optimisation, worst compatible order, and nested rank cuts."""
from itertools import accumulate, combinations, permutations, product

from check_face_flow import families


def check():
    bits = (1, 2, 4, 8)
    sets = range(16)
    orders = [tuple(accumulate(p)) for p in permutations(bits)]
    pairs = list(combinations(bits, 2))
    posets = set()
    for mask in range(1 << len(pairs)):
        arcs = [e for j, e in enumerate(pairs) if mask >> j & 1]
        posets.add(tuple(s for s in sets if all(s & a or not s & b for a, b in arcs)))
    checked = 0
    for r in range(5):
        for bases in families(bits, sets, r):
            count = {b: [(b & s).bit_count() for s in sets] for b in bases}
            rank = [max(count[b][s] for b in bases) for s in sets]
            for ideals in posets:
                extensions = [p for p in orders if all(i in ideals for i in p)]
                for d, c in product(bases, repeat=2):
                    def distance(cuts):
                        return min((e & ~d).bit_count() for e in bases
                                   if all(count[e][s] >= count[c][s] for s in cuts))

                    best = {0: 0}
                    for i in ideals[1:]:
                        best[i] = max(count[c][i] - rank[j | (i & d)] + best[j]
                                      for j in ideals if j < i and not j & ~i)
                    direct = distance(ideals)
                    worst = max(map(distance, extensions))
                    assert direct == worst == max(best.values()), (bases, ideals, c, d)
                    checked += 1
    print(checked, 'instances agree')


if __name__ == '__main__':
    check()
