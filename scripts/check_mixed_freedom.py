"""Check freedom, disjoint packing and repeated nominations on small binary inputs."""
from collections import Counter
from random import Random

from check_pilot_rigidity import bits, rank_table

rng = Random(83927)
stats = Counter()


def greedy(rank, e, order):
    a = win = 0
    for x in order:
        if x & e:
            if rank[a | x] > rank[a]:
                win |= x
            a |= x
    return win


def freedom(rank, e, x):
    if rank[x] == 0:
        return 0
    if rank[e ^ x] < rank[e]:
        return float('inf')
    # Compute components by rank-additive cuts, independently of a basis.
    a = e ^ x
    count = 0
    while a:
        y = a & -a
        c = a
        b = a
        while b:
            if b & y and rank[b]+rank[a ^ b] == rank[a]:
                c &= b
            b = (b-1) & a
        if rank[e ^ x ^ c] < rank[e ^ c]:
            count += 1
        a ^= c
    return count


def check(cols, t, size):
    n = len(cols)
    full = (1 << n)-1
    rank = rank_table(cols)
    order = list(bits(full))
    rng.shuffle(order)
    truth = greedy(rank, full, order)
    marks = {}
    for x in order:
        b = x + sum(rng.sample(list(bits(full ^ x)), size-1))
        if freedom(rank, full ^ (b ^ x), x) >= t:
            marks[x] = b
    e = full
    for j in range(size):
        pack = []
        used = 0
        for x, b in marks.items():
            if x & e and not b & used & e:
                pack.append((x, b & e))
                used |= b & e
        if not pack:
            break
        deleted = 0
        rest = []
        for x, b in pack:
            assert freedom(rank, e ^ (b ^ x), x) >= t
            if rank[e ^ deleted ^ b] == rank[e]:
                deleted |= b
            else:
                rest.append(b)
        assert (len(pack)-len(rest))*t <= e.bit_count()-1
        live = e ^ deleted
        opt = greedy(rank, live, order)
        guesses = 0
        for b in rest:
            assert rank[live ^ b] < rank[live]
            c = b
            for y in bits(b):
                if rank[live ^ c ^ y] < rank[live]:
                    c ^= y
            assert c and all(rank[live ^ c ^ y] == rank[live] for y in bits(c))
            guesses |= next(y for y in order if y & c)
        assert guesses.bit_count() == len(rest) and not guesses & ~opt
        errors = (guesses & ~truth).bit_count()
        assert errors <= (full ^ live).bit_count()
        e ^= used
        stats['rounds'] += 1
        stats['nominations'] += len(rest)
        stats['errors'] += errors
    assert not any(x & e for x in marks)
    stats['instances'] += 1


if __name__ == '__main__':
    for _ in range(800):
        n = rng.randint(4, 10)
        r = rng.randrange(1, n)
        check([rng.randrange(1 << r) for _ in range(n)], rng.randint(2, 5), rng.randint(1, 4))
    # A cycle of m+1 edges with m-1 edges doubled.
    for m in range(3, 7):
        cols = [1 << i for i in range(m)] + [1 << i for i in range(m-1)] + [(1 << m)-1]
        rank = rank_table(cols)
        full = (1 << (2*m))-1
        assert rank[(1 << m)-1] == rank[full >> m << m] == m
        for i in range(m-1):
            assert rank[full ^ (1 << i) ^ (1 << (i+m))] == m
            assert freedom(rank, full ^ (1 << (i+m)), 1 << i) == m
    print(stats)
