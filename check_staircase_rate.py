"""All subset ranks, connectivity and recovery on small free products."""
from itertools import permutations, product

from check_boundary import greedy


def check(columns, t, d):
    m = len(columns)
    assert d >= m
    k = 2*d+1
    basis = sorted(greedy(columns, (), range(m)))
    nonbasis = sorted(set(range(m)) - set(basis))
    order = basis + nonbasis
    real = [2*i + int(x in basis) for i, x in enumerate(order)]
    dummy = [j ^ 1 for j in real]
    n = 2*m*t + 2*k
    top = n//2
    local = []
    for s in range(1 << (2*m)):
        ids = [x for x, j in zip(order, real) if (s >> j) & 1]
        local.append(len(greedy(columns, (), ids)) +
                     sum((s >> j) & 1 for j in dummy[len(basis):]))

    def middle(s):
        r, size = 0, 0
        for i in reversed(range(t)):
            x = (s >> (2*m*i)) & ((1 << (2*m))-1)
            r = min(local[x] + size, m + r)
            size += x.bit_count()
        return r

    def rank(x):
        return min(top, x.bit_count(), k + middle(x >> k) + (x >> (n-k)).bit_count())

    def stair(x):
        return min(i + (x >> (2*i)).bit_count() for i in range(top+1))

    for i in range(n+1):
        assert rank((1 << i)-1) == min(i, top, d+(i+1)//2), (columns, t, d, i, rank((1 << i)-1), local[:8])

    # Sliding either padding subset to an end attains both extrema
    # of staircase rank at fixed counts. True rank ignores these positions.
    full = (1 << n)-1
    count = 0
    for s, a, b in product(range(1 << (2*m*t)), range(k+1), range(k+1)):
        early = ((1 << a)-1) | (s << k) | (((1 << b)-1) << (n-k))
        late = (((1 << a)-1) << (k-a)) | (s << k) | (((1 << b)-1) << (n-b))
        val = rank(early)
        assert stair(late) <= val <= stair(early) + d
        assert val + rank(full ^ early) >= top + min(k, early.bit_count(), n-early.bit_count())
        count += 1

    # Place complete packets in successive intervals, real labels first.
    for i in range(t):
        offset = k+2*m*i
        for perm in permutations(range(m)):
            prefix = (1 << offset)-1
            picked = set()
            for x in perm:
                nxt = prefix | (1 << (offset+real[order.index(x)]))
                if rank(nxt) > rank(prefix):
                    picked.add(x)
                prefix = nxt
            assert picked == greedy(columns, (), perm)
    return count


if __name__ == '__main__':
    tests = [([0], 3, 1), ([1], 3, 2), ([1, 1], 2, 2),
             ([1, 2, 3], 2, 3), ([1, 2, 0, 1], 1, 5)]
    print(sum(check(*case) for case in tests), 'middle subsets and padding count pairs')
