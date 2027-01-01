"""Verify marginal nesting on all four-element matroids and separated quotas."""
from itertools import permutations, product

from check_layer_walk import bits, families


def partitions(n):
    if not n:
        yield ()
        return
    x = 1 << (n-1)
    for groups in partitions(n-1):
        yield groups + (x,)
        for i, b in enumerate(groups):
            yield groups[:i] + (b | x,) + groups[i+1:]


def estimates(rank, groups):
    flats = [z for z in range(16)
             if all(rank[z | x] > rank[z] for x in bits(15 ^ z))
             and all(rank[z ^ x] == rank[z] for x in bits(z))]
    height = {}
    for z in reversed(flats):
        height[z] = 1 + max((h for w,h in height.items() if z & w == z), default=-1)
    outside = {z: [(b & ~z).bit_count() for b in groups] for z in flats}
    s = max(sum(0 < d < b.bit_count() for d,b in zip(row, groups))
            for row in outside.values())
    ks = range(1 << len(groups))
    last = None
    for q in [1,2,4]:
        def price(z, x):
            return (rank[z] // q * q
                    - (8*s+2)*(0 if q == 1 else q)*(1 << height[z])
                    + sum(outside[z][i]//q*q+q-1
                          for i in range(len(groups)) if x >> i & 1))
        u = [min(price(z, x) for z in flats) for x in ks]
        if q == 1:
            assert u == [rank[sum(b for i,b in enumerate(groups) if x >> i & 1)]
                         for x in ks]
        for x in ks:
            for y in ks:
                assert u[x] + u[y] >= u[x & y] + u[x | y]
                if last and x & y == x:
                    assert u[y]-u[x] >= last[y]-last[x]
        last = u
    return s


def regroup():
    # Three disjoint sets of three, global rank four, caps two or three.
    # Test unsorted lists for every multiset order.
    n = 0
    for order in set(permutations((0,0,0,1,1,1,2,2,2))):
        def answer(caps):
            used = [0]*3
            for x in order:
                take = int(sum(used) < 4 and used[x] < caps[x])
                used[x] += take
                yield take
        # Store all eight possible rows.
        table = {c: tuple(answer([3-i for i in c]))
                 for c in product((0,1), repeat=3)}
        # Vary the first and last rows around two opposite rows.
        for t in (3,4):
            for b in range(8):
                cols = [(b >> i & 1, 1, 0, (b >> ((i+1)%3)) & 1)[:t] for i in range(3)]
                raw = [table[row] for row in zip(*cols)]
                sorted_rows = [table[row] for row in zip(*(sorted(c) for c in cols))]
                for a,bits_ in zip(zip(*raw), zip(*sorted_rows)):
                    assert sum(a) == sum(bits_)
                    assert abs(sum(a)-2*sum(bits_[1::2])) <= 1
                n += 1
    return n


if __name__ == '__main__':
    tests = split = 0
    for bases in families(4):
        r = [max((a & b).bit_count() for b in bases) for a in range(16)]
        for groups in partitions(4):
            tests += 1
            split += estimates(r, groups) > 0
    print(tests, 'grouped matroids,', split, 'with a split group')
    print(regroup(), 'quota tests')
