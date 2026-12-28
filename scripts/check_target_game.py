"""Compute both extremal play lengths and the two certificate minima."""
from functools import lru_cache
from random import Random

from check_target_pivots import binary_rank, greedy
from check_tight_lift import matroids, orders, sets


def subs(s):
    a = s
    while True:
        yield a
        if not a:
            return
        a = (a-1) & s


def check(rank, order, base, weighted=False):
    price = {x: (x.bit_length()**2 % 7 if weighted else 1) for x in order}

    def cost(a):
        return sum(price[x] for x in order if x & a)

    n = len(order)
    all_bits = (1 << n)-1
    size = rank(all_bits)
    count = 0
    for index, b in enumerate(order):
        if not b & base:
            continue
        cheap = sum(order[:index])
        dear = all_bits ^ cheap ^ b
        loss = rank(cheap | b) == rank(cheap)
        if loss:
            opt = min(cost(a) for a in subs(cheap & ~base)
                      if rank((cheap & base) | a | b) == rank((cheap & base) | a))
        else:
            opt = min(cost(a) for a in subs(dear & base)
                      if rank((cheap | base) ^ a) > rank((cheap | base) ^ a ^ b))

        @lru_cache(None)
        def play(d):
            offers = [y for y in order[:index] if not y & d and rank(d ^ y ^ b) == size]
            if not offers:
                assert not loss
                return 0, 0, 0
            values = []
            for y in offers:
                moves = [j for j in reversed(order[index+1:]) if j & d and rank(d ^ y ^ j) == size]
                if not moves:
                    assert loss
                    values.append((price[y],)*3)
                else:
                    children = [tuple(c + price[y if loss else j] for c in play(d ^ y ^ j))
                                for j in moves]
                    values.append((min(c[0] for c in children),
                                   (max if loss else min)(c[1] for c in children),
                                   children[0][2]))
            return min(c[0] for c in values), (min if loss else max)(c[1] for c in values), values[0][2]

        shortest, forced, extreme = play(base)
        assert shortest == forced == opt <= extreme
        count += 1
    return count


if __name__ == '__main__':
    count = 0
    for bases in matroids():
        r = [max((s & a).bit_count() for a in bases) for s in sets]
        for order in orders:
            for base in bases:
                for weighted in (False, True):
                    count += check(r.__getitem__, order, base, weighted)
    print(count, 'four-label game checks passed')
    rng = Random(587)
    count = 0
    for _ in range(800):
        n = rng.randrange(5, 12)
        d = rng.randrange(1, n)
        order = [1 << i for i in range(n)]
        rank = binary_rank({x: rng.getrandbits(d) for x in order})
        base = greedy(rank, order)
        rng.shuffle(order)
        for weighted in (False, True):
            count += check(rank, order, base, weighted)
    print(count, 'binary game checks passed')
