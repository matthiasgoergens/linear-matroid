"""Exercise both ordered sample tasks on every split of small binary inputs."""
from random import Random

from check_boundary import greedy
from check_diagonal_repair import contract, cut, dual, solve


def check(rng, n):
    E = set(range(n))
    order = rng.sample(range(n), n)
    dim = rng.randrange(1, n+1)
    cols = [rng.randrange(1 << dim) for _ in E]
    subsets = [frozenset(x for x in E if mask >> x & 1) for mask in range(1 << n)]
    ranks = {A: len(greedy(cols, (), A)) for A in subsets}

    def rank(A):
        return ranks[frozenset(A)]

    G = solve(rank, E, order)
    for R in subsets:
        T = E-R
        k = cut(rank, E, R)
        P = solve(rank, R, order)
        Z = T-solve(contract(rank, R), T, order)
        yes, no = T-Z, set(R-P)
        samples = []
        for pool, task, priority, fixed in (
            (P, dual(contract(rank, T), P), order[::-1], yes),
            (Z, dual(contract(dual(rank, E), R), Z), order, no)):
            assert task(pool) == k
            sample = {x for x in sorted(pool) if rng.randrange(2)}
            samples.append((task, sample))
            answer = solve(task, sample, priority)
            prefix = set()
            for x in priority:
                if x in pool and task(prefix | {x}) == task(prefix):
                    fixed.add(x)
                if x in answer:
                    prefix.add(x)
        assert yes <= G and no.isdisjoint(G)
        assert yes | solve(contract(rank, yes), E-yes-no, order) == G
        for X in subsets:
            assert sum(cut(f, A, X) for f, A in samples) <= cut(rank, E, X)
    return len(subsets), len(subsets)**2


if __name__ == '__main__':
    rng = Random(812)
    results = [check(rng, rng.randrange(1, 8)) for _ in range(100)]
    print(sum(x for x, _ in results), 'ordered splits and',
          sum(y for _, y in results), 'cut tests passed')
