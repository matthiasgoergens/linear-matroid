"""Check the lifted mask argument for every four-label matroid.

A flag is -1 for deleted, 0 for free and 1 for contracted. The
contraction may be dependent. A wider band frees some forced labels.
"""
from collections import Counter
from itertools import product

from check_layer_walk import bits, families, subsets


def check(bases):
    rank = [max((z & b).bit_count() for b in bases) for z in range(16)]
    masks = {}
    for flags in product((-1, 0, 1), repeat=4):
        forced = sum(1 << i for i, f in enumerate(flags) if f == 1)
        free = sum(1 << i for i, f in enumerate(flags) if f == 0)
        answer = forced
        for x in bits(free):
            if rank[answer | x] > rank[answer]:
                answer |= x
        masks[forced, free] = answer
    true = masks[0, 15]
    count = Counter()
    for (forced, free), old in masks.items():
        wrong = ((true ^ forced) & ~free).bit_count()
        assert (old ^ true).bit_count() <= 2*wrong
        for opened in subsets(15 ^ free):
            new = masks[forced & ~opened, free | opened]
            assert (old ^ new).bit_count() <= 4*wrong
            count['expansions'] += 1
            count['dependent'] += rank[forced] < forced.bit_count()
            count['changed'] += old != new
    return count


if __name__ == '__main__':
    total = Counter()
    for family in families(4):
        total.update(check(family))
    print(dict(total))
