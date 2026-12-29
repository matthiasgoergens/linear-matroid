"""Use an eight-element binary example and check circuit intersection certificates exactly."""
from itertools import combinations


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x


def subsets(mask, size):
    for items in combinations(bits(mask), size):
        yield sum(items)


def rank_table(cols):
    span = [{0}]
    for v in cols:
        span += [s | {x ^ v for x in s} for s in span]
    return [len(s).bit_length()-1 for s in span]


def certificates(r, block_size):
    e = len(r)-1
    certs = {}
    for g in subsets(e, r[e]):
        if r[g] != r[e]:
            continue
        circuits = [y | sum(x for x in bits(g) if r[(g ^ x) | y] == r[g])
                    for y in bits(e ^ g)]
        for c in circuits:
            assert r[c] == c.bit_count()-1
            assert all(r[c ^ x] == r[c] for x in bits(c))
        for x in bits(g):
            for mates in subsets(e ^ x, block_size-1):
                if (x, mates) in certs:
                    continue
                cut = e
                chosen = []
                for c in circuits:
                    if x & c and not mates & c:
                        assert r[c] == (c & g).bit_count()
                        cut &= c
                        assert r[cut] == (cut & g).bit_count()
                        chosen.append(c)
                if cut == x:
                    certs[x, mates] = g, chosen
    return certs


def check(cols, block_size):
    r = rank_table(cols)
    e = len(r)-1
    dual = [x.bit_count()+r[e ^ x]-r[e] for x in range(e+1)]
    assert r[e] == len(cols)//2
    assert r[(1 << r[e])-1] == r[e] == r[e ^ ((1 << r[e])-1)]
    target = {(x, b) for x in bits(e) for b in subsets(e ^ x, block_size-1)}
    for table in (r, dual):
        if certificates(table, block_size).keys() != target:
            return False
    return True


if __name__ == '__main__':
    # Standard basis and all vectors of weight three.
    assert check([1, 2, 4, 8, 7, 11, 13, 14], 2)
    print("Verified all 112 marked pair choices across both orientations.")
