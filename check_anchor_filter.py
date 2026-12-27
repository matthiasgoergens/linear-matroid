"""Exact small scans for nested pilots, shared light lists and reconstruction."""
from itertools import product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_release_context import subsets


def verify(rank, order, B, A, blocks, rng):
    E = frozenset(order)
    fixed = scan(rank, B-A, [x for x in order if x not in B-A])
    rows = B-A
    ext = E-rows-fixed
    prev = set()
    sample = ext
    tests = 0
    for level in blocks:
        sample = frozenset(x for x in sample if rng.randrange(2))
        keep = set()
        for U in level:
            forced = fixed | (rows-U)
            inside = rows & U

            def solve(S, contract=frozenset()):
                return contract | scan(rank, forced | contract,
                                       [x for x in order if x in (S | inside)-contract])

            exact = solve(ext)
            pilot = solve(sample)
            assert solve(sample, prev & inside) == pilot
            keep |= pilot & inside
            light = {x for x in ext-U if x in solve(sample | {x})}
            assert solve((ext & U) | light) == exact
            assert light & sample == pilot-U
            if len(ext) <= 5:
                hits = cost = 0
                for S in subsets(list(ext)):
                    mass = 3**(len(ext)-len(S))
                    hits += mass*len(solve(S)-U)
                    cost += mass*sum(x in solve(S | {x}) for x in ext-U)
                assert cost == 4*hits
            tests += 1
        prev = keep
    return tests


def obstruction(k):
    # k blocks of k triples. One bundle of k copies per column.
    N = k*k
    b = [1 << i for i in range(N)]
    r = [x << N for x in b]
    z = [x ^ y for x, y in zip(b, r)]
    copies = [sum(b[j::k]) for j in range(k)] * k
    cols = z + b + copies + r
    rank = lambda W: len(greedy(cols, (), W))
    for start in range(0, N, k):
        for size in (1, k):
            U = set(range(start, start+size))
            forced = set(range(N)) | {3*N+i for i in range(N) if i not in U}
            for mask in product((0, 1), repeat=size):
                offers = [N+i for i, yes in zip(sorted(U), mask) if yes]
                offers += list(range(2*N, 2*N+k))
                offers += [3*N+i for i in sorted(U)]
                got = scan(rank, forced, offers)
                assert len({x for x in got if 2*N <= x < 3*N}) == size-sum(mask)


if __name__ == '__main__':
    rng = Random(12308)
    tests = 0
    for j in range(180):
        E = list(range(8))
        cols = [rng.randrange(16) for _ in E]
        rank = vamos if j % 2 else lambda W: len(greedy(cols, (), W))
        order = rng.sample(E, len(E))
        B = frozenset(scan(rank, set(), rng.sample(E, len(E))))
        A = frozenset(x for x in E if rng.randrange(2))
        perm = rng.sample(E, len(E))
        levels = [[frozenset(perm[i:i+s]) for i in range(0, 8, s)] for s in (1, 2, 4, 8)]
        tests += verify(rank, order, B, A, levels, rng)
        dual = lambda W: len(W)+rank(set(E)-W)-len(B)
        tests += verify(dual, order[::-1], frozenset(E)-B, A, levels, rng)
    obstruction(4)
    print(tests, 'block solves on binary and Vamos examples, plus binary obstruction')
