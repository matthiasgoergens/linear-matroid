"""Arbitrary old anchors, all new samples and both directional additions."""
from functools import lru_cache
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_release_context import subsets


def check(rank, order, B, blocks):
    E = frozenset(order)
    ids = frozenset(range(len(blocks)))
    trials = [(s, frozenset().union(*(blocks[i] for i in s)),
               3**(len(ids)-len(s))) for s in subsets(ids)]

    @lru_cache(None)
    def face(V):
        return frozenset(scan(rank, B-V, [x for x in order if x in V]))

    @lru_cache(None)
    def train(A, dual):
        V = A | (B if dual else E-B)
        return V-face(V) if dual else face(V)

    def cut(T):
        return len(face((B & T) | (E-B-T))-B)

    for A in subsets(order):
        for dual in (False, True):
            base = train(A, dual)
            balance = 0
            for s, T, mass in trials:
                old = train(A | T, dual)
                assert base <= old
                a = len(old-base-T)
                assert a <= cut(T)+cut(E-T)
                cert = set(old)
                h = 0
                for i, U in enumerate(blocks):
                    now = train(A | T | U, dual)
                    assert old <= now
                    cert.update(now & U)
                    h += len(now-old-U)
                    if i in s:
                        assert now == old
                    for x in U:
                        child = train(A | T | {x}, dual)
                        opposite = train(A | T | {x}, not dual)
                        if x in child:
                            assert x in now
                        if x in opposite:
                            assert x not in now
                assert cert <= train(E, dual)
                assert len(cert)+h == len(train(E, dual))
                balance += mass*(h-4*a)
            assert balance == 0
    return 2**len(E)*len(trials)*2


if __name__ == '__main__':
    rng = Random(458)
    count = 0
    for j in range(32):
        n = 8 if j % 2 else 7
        E = list(range(n))
        cols = [rng.randrange(16) for _ in E]
        rank = vamos if j % 2 else lambda Y: len(greedy(cols, (), Y))
        B = frozenset(scan(rank, set(), rng.sample(E, n)))
        q = rng.randrange(2, 6)
        perm = rng.sample(E, n)
        blocks = [frozenset(perm[i::q]) for i in range(q)]
        count += check(rank, rng.sample(E, n), B, blocks)
    print(count, 'anchor/sample/direction combinations on binary and Vamos inputs')
