"""Fresh training, pilot additions, individual tests and changing certificates."""
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_release_context import subsets


def check(rank, order, B, blocks, T, W, Z, rng):
    E = frozenset(order)
    X = E-B
    G = scan(rank, set(), order)
    assert W <= G and not Z & G

    def F(A, Y):
        return frozenset(scan(rank, B-A, [x for x in order if x in (B & A) | Y]))

    H = F(T, X)
    W = W | H
    outside = [F(T | i, X)-H-i for i in blocks]
    covered = W.copy()
    rare = 0
    for i, ext in zip(blocks, outside):
        prev = (W-H) & i
        rare += int(not prev <= F(T | i, X))
        frozen = (B-T-i) | H | prev
        allowed = (i-W-Z) | ext
        result = scan(rank, frozen, [x for x in order if x in allowed])
        assert result == scan(rank, frozen, order)
        assert result <= G
        covered |= result & i
    assert len(G-covered) <= sum(map(len, outside))

    V = X-H
    # All outsider masks for one fresh block mask, and all fresh
    # block masks for one outsider mask. Use fair coins for both.
    R = frozenset().union(*(i for i in blocks if rng.randrange(2)))
    common = private = common_hits = private_hits = 0
    for Q in subsets(V):
        Y = (H-B) | Q
        A = T | R
        base = F(A, Y)
        assert H <= base
        pool = set(base-H)
        for y in V-Q:
            if y in F(A, Y | {y}):
                pool.add(y)
        common += len(pool & V)
        common_hits += len((base-H) & V)
        err = external = 0
        for i, ext in zip(blocks, outside):
            full = F(A | i, Y)
            gains = full-base
            assert base <= full and len(gains) == len((B & i)-A)
            err += len(gains-B)
            external += len(gains-i)
            local = set(gains-i)
            for y in V-Q-i-pool:
                if y in F(A | i, Y | {y}):
                    local.add(y)
            assert pool.isdisjoint(local)
            assert ext <= pool | local
            frozen = (B-T-i) | H | ((W-H) & i)
            allowed = (i-W-Z) | ((pool | local)-i-frozen)
            assert scan(rank, frozen, [x for x in order if x in allowed]) == scan(rank, frozen, order)
            # Pilot correction really starts from a basis.
            pilot_fixed = (B-A-i) | base
            ref = (B & i)-A
            assert rank(pilot_fixed | ref) == len(B) == len(pilot_fixed) + len(ref)
            assert scan(rank, pilot_fixed, [x for x in order if x in B | Y]) == gains
            private += len(local & V)
            private_hits += len((gains-i) & V)
        assert err <= len(Q) + external
    assert common == 2*common_hits and private == 2*private_hits

    Y = (H-B) | {y for y in V if rng.randrange(2)}
    balance = 0
    for ids in subsets(range(len(blocks))):
        R = frozenset().union(*(blocks[i] for i in ids))
        A = T | R
        base = F(A, Y)
        h = sum(len(F(A | i, Y)-base-i) for i in blocks)
        drift = len(base-H-R)
        assert drift <= len(F(R, X-R)-B) + len(F(E-R, X & R)-B)
        balance += h-2*drift
    assert balance == 0
    return covered, rare


if __name__ == '__main__':
    rng = Random(298)
    cases = rare = 0
    for j in range(400):
        n = 8
        E = frozenset(range(n))
        cols = [rng.randrange(32) for _ in E]
        rank = vamos if j % 2 else lambda Y: len(greedy(cols, (), Y))
        dual = lambda Y: len(Y) - rank(E) + rank(E-Y)
        B = frozenset(scan(rank, set(), rng.sample(range(n), n)))
        order = rng.sample(range(n), n)
        W, Z = set(), set()
        for k in (5, 4, 3, 2, 1):
            perm = rng.sample(range(n), n)
            blocks = [frozenset(perm[i::k]) for i in range(k)]
            for M, seq, D in ((rank, order, B), (dual, order[::-1], E-B)):
                T = frozenset().union(*(i for i in blocks if rng.randrange(4) == 0))
                W, count = check(M, seq, D, blocks, T, W, Z, rng)
                W, Z = Z, W
                rare += count
                cases += 1
        assert W == scan(rank, set(), order) and Z == E-W
    print(cases, 'block experiments,', rare, 'reused batches not locally optimal')
