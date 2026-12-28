"""Cross-only winner lists versus prefix connectivity and aligned intervals.

All computations use actual order and rank scans. No comparison costs tested.
"""
from itertools import permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(order, basis, rank):
    e = frozenset(order)
    assert rank(e) == rank(basis) == len(basis)
    prefixes = [frozenset(order[:i]) for i in range(len(order)+1)]
    aligned = [i for i, p in enumerate(prefixes) if rank(p) == len(p & basis)]
    # The finest partition by aligned boundaries suffices for the additive
    # claim. Check every interval between two such boundaries separately.
    intervals = [(prefixes[i], prefixes[j]-prefixes[i], order[i:j])
                 for i in aligned for j in aligned if i < j and (i, j) != (0, len(e))]
    for side in subsets(e):
        # Use the side as the source of challengers. Its complement gives
        # the other list length by duality (count displaced rows).
        free = basis ^ side
        winners = scan(rank, basis & side, [x for x in order if x in free])
        challengers = winners - basis
        prev = 0
        for i, p in enumerate(prefixes):
            fixed = basis & p
            active = basis ^ p
            gain = rank(fixed | (active & side)) - len(fixed) - len((basis-p) & side)
            # The bound already holds counting only challengers before the
            # boundary. Adding both orientations gives lambda on the minor.
            assert gain <= len(challengers & p)
            if i:
                x = order[i-1]
                assert gain - prev == int(x in challengers) - int(x in basis-side-winners)
            prev = gain
        assert prev == 0
        for before, block, seq in intervals:
            frozen = before | (basis & side & block)
            local = scan(rank, frozen, [x for x in seq if x in free])
            assert local == winners & block
    return (1 << len(e)) * len(prefixes), (1 << len(e)) * len(intervals)


def test():
    cuts = pieces = 0
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            c, p = check(order, frozenset(range(3)), table.__getitem__)
            cuts += c
            pieces += p
    rng = Random(9252)
    for _ in range(100):
        basis = frozenset(scan(vamos, set(), rng.sample(range(8), 8)))
        c, p = check(rng.sample(range(8), 8), basis, vamos)
        cuts += c
        pieces += p
    print('7680 ordered binary and 100 Vamos cases passed')
    print(f'{cuts} oriented prefix bounds and {pieces} aligned interval restrictions')


if __name__ == '__main__':
    test()
