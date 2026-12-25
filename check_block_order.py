"""Exact small binary checks for BLOCK_ORDER.md. Orders are cheap first."""
from functools import lru_cache
from itertools import permutations
from math import factorial
from random import Random


def check(blocks, vectors, sources):
    m = len(blocks)
    sizes = tuple(map(len, blocks))
    zero = (0,) * m

    @lru_cache(None)
    def rank(state):
        pivots = {}
        for i, k in enumerate(state):
            for x in blocks[i][:k]:
                a = vectors[x]
                while a:
                    j = a.bit_length()
                    if j not in pivots:
                        pivots[j] = a
                        break
                    a ^= pivots[j]
        return len(pivots)

    assert len(sources) == rank(sizes)

    def next_step(state, i):
        x = blocks[i][state[i]]
        new = state[:i] + (state[i]+1,) + state[i+1:]
        return new, int(x not in sources and rank(new) > rank(state))

    @lru_cache(None)
    def best(state):
        return max((v + best(new) for i in range(m) if state[i] < sizes[i]
                    for new, v in [next_step(state, i)]), default=0)

    b = best(zero)
    sums = [0]*(m+1)
    for order in permutations(range(m)):
        state = zero
        score = 0
        for k, i in enumerate(order, 1):
            while state[i] < sizes[i]:
                state, v = next_step(state, i)
                score += v
            sums[k] += score
    for k in range(m):
        assert (m-k)*b*factorial(m) <= m*((m-k)*(sums[k+1]-sums[k])+sums[k])
    assert 1000*b*factorial(m) <= 2719*sums[m]
    return (sums[m], b*factorial(m))


if __name__ == '__main__':
    rng = Random(593392)
    lowest = 1
    # Only one of the two block orders wins the parallel target.
    assert check([[0], [1]], [1, 1], {0}) == (1, 2)
    assert check([[i] for i in range(6)], [1, 2, 4, 1, 3, 7], {0, 1, 2}) == (1068, 2160)
    for _ in range(1000):
        r = rng.randrange(1, 7)
        n = 2*r
        vec = [1 << i for i in range(r)] + [rng.randrange(1 << r) for i in range(r)]
        m = rng.randint(2, min(n, 5))
        labels = rng.sample(range(n), n)
        stops = [0] + sorted(rng.sample(range(1, n), m-1)) + [n]
        blocks = [labels[i:j] for i, j in zip(stops, stops[1:])]
        ref = set(rng.sample(range(n), r))
        score, opt = check(blocks, vec, ref)
        if opt:
            lowest = min(lowest, score / opt)
    print('1000 binary instances passed; lowest nonzero-optimum ratio', lowest)
