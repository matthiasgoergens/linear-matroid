"""Check the relaxed merge by direct search, worst-order clamps and ideal DP."""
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
    count = [[(b & s).bit_count() for s in sets] for b in sets]
    checked = 0
    for r in range(5):
        for bases in families(bits, sets, r):
            rank = [max(count[b][s] for b in bases) for s in sets]
            for ideals in posets:
                extensions = [p for p in orders if all(i in ideals for i in p)]
                virtual = [b for b in sets if b.bit_count() == r
                           and all(count[b][s] <= rank[s] for s in ideals)]
                for d, c, t in product(virtual, virtual, range(2)):
                    direct = min(count[e][15 ^ d] for e in virtual
                                 if all(count[e][s]+t >= count[c][s] for s in ideals))

                    closest = min(((e & ~d).bit_count(), (e & ~c).bit_count())
                                  for e in virtual
                                  if all(count[e][s]+t >= count[c][s] for s in ideals))
                    for e in virtual:
                        if ((e & ~d).bit_count(), (e & ~c).bit_count()) != closest:
                            continue
                        if all(count[e][s]+t >= count[c][s] for s in ideals):
                            assert not (d & c & ~e or e & ~(d | c))

                    def scan(p):
                        level = total = prev = 0
                        for i in p:
                            new = min(rank[i]-count[d][i],
                                      max(level, count[c][i]-count[d][i]-t))
                            assert 0 <= new-level+count[d][i ^ prev] <= 1
                            total += max(0, new-level)
                            level, prev = new, i
                        return total

                    best = {0: 0}
                    for i in ideals[1:]:
                        best[i] = max(best[j] + max(0, count[c][i]-count[d][i]-t
                                                    -rank[j]+count[d][j])
                                      for j in ideals if j < i and not j & ~i)
                    worst = max(map(scan, extensions))
                    assert direct == worst == best[15], (bases, ideals, c, d, t)
                    checked += 1
    print(checked, 'relaxed instances agree')


if __name__ == '__main__':
    check()
