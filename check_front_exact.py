"""Compute the exact batch gain by dynamic programming on marked frontiers."""
from functools import cache
from itertools import permutations
from random import Random

from check_range_cube import greedy


def bits(s):
    while s:
        x = s & -s
        yield x
        s -= x


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def maximum(pred, rank):
    """pred[i] is a bit mask. Return the gain, one starting order and marks."""
    n = len(pred)
    full = (1 << n) - 1

    @cache
    def front(i):
        return sum(1 << j for j, p in enumerate(pred)
                   if not i >> j & 1 and not p & ~i)

    # Before marking newly available labels, optimise over their marks.
    @cache
    def expose(i, kept, new):
        return max(step(i, kept | t) for t in subsets(new))

    @cache
    def step(i, s):
        if i == full:
            return 0, (), 0
        best = None
        for x in bits(front(i)):
            j = i | x
            reward = (not s & x and rank(j) > rank(i)
                      and rank(i | s) == rank(j | s))
            d, order, marks = expose(j, s & ~x, front(j) & ~front(i))
            candidate = d + reward, (x.bit_length()-1,) + order, marks | s
            if best is None or candidate > best:
                best = candidate
        if best is None:
            raise ValueError("cyclic constraints")
        return best

    return expose(0, 0, front(0))


def brute(pred, cols):
    # Enumerate all starting orders and all subsets of earliest moves.
    n = len(cols)
    best = 0
    for order in permutations(range(n)):
        pos = list(map(order.index, range(n)))
        last = [max((pos[x.bit_length()-1] for x in bits(p)), default=-1) for p in pred]
        if any(l >= a for l, a in zip(last, pos)):
            continue
        basis = greedy(order, cols)
        for s in range(1 << n):
            def key(j):
                return (2*last[j]+1 if s >> j & 1 else 2*pos[j], pos[j])
            new = greedy(sorted(order, key=key), cols)
            best = max(best, (new & ~basis).bit_count())
    return best


def check(pred, cols):
    @cache
    def rank(s):
        return greedy([x.bit_length()-1 for x in bits(s)], cols).bit_count()
    d, order, marks = maximum(pred, rank)
    i = score = 0
    for j in order:
        x = 1 << j
        assert not (i & x or pred[j] & ~i)
        s = sum(1 << k for k, p in enumerate(pred) if not p & ~i) & marks & ~i
        score += not s & x and rank(i | x) > rank(i) and rank(i | s | x) == rank(i | s)
        i |= x
    assert i == (1 << len(cols))-1
    assert score == d == brute(pred, cols)


if __name__ == '__main__':
    rng = Random(551)
    for _ in range(100):
        pred = [rng.randrange(1 << i) for i in range(5)]
        check(pred, [rng.randrange(8) for _ in pred])
    print("100 binary instances verified")
    for length in (2, 4, 8):
        pred = [0 if j % length == 0 else 1 << (j-1) for j in range(4*length)]
        d, _, _ = maximum(pred, lambda s: min(2*length, s.bit_count()))
        print("four chains of length", length, "gain", d)
