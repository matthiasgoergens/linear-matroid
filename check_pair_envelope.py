"""Exhaustively check the minimum paired extension on binary [I3 | A]."""
from functools import lru_cache
from itertools import product
from random import Random
from check_boundary import greedy


def blocks(cols):
    @lru_cache(None)
    def rank(s):
        return len(greedy(cols, (), s))

    @lru_cache(None)
    def best(s):
        rest = set(range(len(cols))) - s
        if not rest:
            return 0, ()
        choices = []
        for x in rest:
            sx = s | {x}
            k, tail = best(sx)
            choices.append((k, ((x,),) + tail))
            if rank(sx) == rank(s):
                continue
            for y in rest:
                if y > x and rank(s | {y}) == rank(sx) == rank(sx | {y}):
                    k, tail = best(sx | {y})
                    choices.append((k+1, ((x, y),) + tail))
        return max(choices)
    return best(frozenset())


def expand(cols, order):
    aug = list(cols)
    early, late, pairs = [], [], []
    prefix = set()
    bit = 1 << max(cols).bit_length()
    for block in order:
        x = block[0]
        if len(block) == 2:
            pairs.append(block)
        else:
            y = len(aug)
            pairs.append((x, y))
            if greedy(cols, prefix, [x]):
                late.append(y)
                aug.append(cols[x])
            else:
                early.append(y)
                aug.append(bit)
                aug[x] ^= bit
                bit <<= 1
        prefix.update(block)
    prefix.clear()
    for x, y in pairs:
        assert greedy(aug, prefix, [x, y]) == {x}
        assert greedy(aug, prefix, [y, x]) == {y}
        prefix.update((x, y))
    return aug, early, late


if __name__ == '__main__':
    rng = Random(923)
    hist = {}
    for A in product(range(8), repeat=3):
        cols = (1, 2, 4) + A
        n = len(cols)
        p, order = blocks(cols)
        hist[p] = hist.get(p, 0) + 1
        aug, early, late = expand(cols, order)
        assert len(aug) == 2*(n-p)
        for x in range(n):
            deletion = cols[:x] + cols[x+1:]
            row = cols[x] & -cols[x]
            contraction = tuple(v ^ cols[x] if v & row else v for v in deletion)
            for minor in (deletion, contraction):
                assert p-1 <= blocks(minor)[0] <= p
        for _ in range(20):
            perm = rng.sample(range(n), n)
            assert greedy(aug, (), early+perm+late) == set(early) | greedy(cols, (), perm)
    print('Paired sizes:', hist)
