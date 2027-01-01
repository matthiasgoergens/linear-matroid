"""Small exact tests of the common-subspace argument on binary columns."""
from itertools import combinations
from random import Random


def span(vectors):
    out = {0}
    for x in vectors:
        out |= {x ^ y for y in out}
    return out


def linear(cols, x):
    out = 0
    while x:
        bit = x & -x
        out ^= cols[bit.bit_length()-1]
        x ^= bit
    return out


def trial(rng, r, n, k, c):
    columns = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(n-r)]
    rng.shuffle(columns)  # positions are cheap to expensive
    G = 0
    for i, col in enumerate(columns):
        if col not in span(v for j, v in enumerate(columns) if G >> j & 1):
            G |= 1 << i
    feasible = [[] for _ in range(1 << r)]
    for x in range(1 << n):
        feasible[linear(columns, x)].append(x)
    assert all(row[0] & ~G == 0 for row in feasible)
    targets = [rng.randrange(1 << r) for _ in range(k)]
    rhs = [linear(targets, i) for i in range(1 << k)]
    truth = [feasible[t][0] for t in rhs]
    # An adversary can always fail on the same cosets of a fixed subspace.
    replies = [feasible[t][0 if t % (1 << c) == 0 else -1] for t in rhs]
    pool = span((x << k) | i for i, x in enumerate(replies))
    best = replies.copy()
    for combined in pool:
        i, x = combined % (1 << k), combined >> k
        assert linear(columns, x) == rhs[i]
        best[i] = min(best[i], x)
    U = span(i for i in range(1 << k) if truth[i] == replies[i])
    assert len(U) >= 1 << (k-c)
    assert all(best[i] == truth[i] for i in U)
    counts = [0] * (1 << k)
    for j in range(n):
        if G >> j & 1:
            counts[sum(((truth[1 << a] >> j) & 1) << a for a in range(k))] += 1
    tests = 0
    for V in {frozenset(span(vs)) for vs in combinations(range(1, 1 << k), k-c)}:
        if len(V) != 1 << (k-c):
            continue
        assert len(U & V) >= 1 << (k-2*c)
        guess = 0
        for i in V:
            guess |= best[i]
        if guess.bit_count() > r:
            continue
        misses = (G & ~guess).bit_count()
        assert misses <= sum(sorted(counts, reverse=True)[:1 << (2*c)])
        assert misses**2 <= (1 << (2*c))*sum(x*x for x in counts)
        tests += 1
    assert tests
    return tests


if __name__ == '__main__':
    rng = Random(445)
    print(sum(trial(rng, 6, 10, 4, 1) for _ in range(200)), 'admissible subspaces checked')
