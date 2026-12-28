"""Check all block samples and all later releases by direct rank scans."""
from functools import lru_cache
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_release_context import subsets


def check(rank, order, B, blocks):
    E = frozenset(order)
    ids = frozenset(range(len(blocks)))
    releases = list(subsets(order))
    samples = list(subsets(ids))

    @lru_cache(None)
    def face(V):
        return frozenset(scan(rank, B-V, [x for x in order if x in V]))

    def labels(s):
        return frozenset().union(*(blocks[i] for i in s))

    @lru_cache(None)
    def train(s, dual):
        A = labels(s)
        V = A | (B if dual else E-B)
        return V-face(V) if dual else face(V)

    def side(s, dual):
        rows = E-B if dual else B
        old = train(s, dual)
        outside = old-labels(s)
        cross = (rows & labels(s)) | (E-rows-labels(s))
        cut = cross-face(cross) if dual else face(cross)
        assert outside <= cut
        cert = set()
        errors = 0
        for i, U in enumerate(blocks):
            now = train(s | {i}, dual)
            assert old <= now
            cert.update(now & U)
            if i in s:
                continue
            fixed = (rows-labels(s)-U) | old
            local = U-old
            V = local
            if dual:
                def rev(Y):
                    return len(Y) + rank(E-Y) - len(B)
                guess = scan(rev, fixed, [x for x in reversed(order) if x in V])
            else:
                guess = scan(rank, fixed, [x for x in order if x in V])
            assert len(guess) == len(rows & U)
            assert ((now-old) & U) <= guess
            errors += len(guess-(now-old))
        assert errors == len(rows)-len(cert), (dual, order, B, blocks, s, old, cert, errors, rows)
        return cert, errors, len(outside)

    sums = [[0, 0], [0, 0]]
    for s in samples:
        parts = [side(s, d) for d in (False, True)]
        for d, (_, err, outside) in enumerate(parts):
            mass = 3**(len(ids)-len(s))  # p=1/4, denominator 4^q
            sums[d][0] += mass*err
            sums[d][1] += mass*outside
        for V in releases:
            for i, U in enumerate(blocks):
                if (labels(s) | U) & B <= V:
                    assert parts[0][0] & U & V <= face(V)
                if (labels(s) | U) - B <= V:
                    assert not parts[1][0] & U & face(V)
    assert all(err == 4*out for err, out in sums)
    return len(samples)*len(releases)


if __name__ == '__main__':
    rng = Random(1921)
    count = 0
    for j in range(400):
        n = 8 if j % 2 else 7
        E = list(range(n))
        cols = [rng.randrange(16) for _ in E]
        rank = vamos if j % 2 else lambda Y: len(greedy(cols, (), Y))
        B = frozenset(scan(rank, set(), rng.sample(E, n)))
        q = rng.randrange(1, 6)
        perm = rng.sample(E, n)
        blocks = [frozenset(perm[i::q]) for i in range(q)]
        count += check(rank, rng.sample(E, n), B, blocks)
    print(count, 'sample/release combinations on 200 binary and 200 Vamos inputs')
