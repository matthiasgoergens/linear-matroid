"""Reduced release requests with nested row delays, using ordered scans."""
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_release_context import subsets


def verify(rank, order, B, A, levels, rng):
    E = set(order)
    opt = scan(rank, set(), order)
    sides = [(rank, order, B, opt),
             (lambda W: len(W)+rank(E-W)-len(B), order[::-1], E-B, E-opt)]
    data = []
    for r, seq, basis, goal in sides:
        old = scan(r, basis-A, [x for x in seq if x not in basis-A])
        D = basis-A
        Y = E-D-old
        active = {y: {b for b in D if seq.index(y) < seq.index(b)
                      and r(old | (D-{b}) | {y}) == len(basis)} for y in Y}
        assert old <= goal
        # Precompute global certificates by full singleton releases.
        cert = old.copy()
        for x in D:
            if x in scan(r, old | (D-{x}), [z for z in seq if z in Y or z == x]):
                cert.add(x)
        data.append((D, Y, old, active, cert, {x: rng.randrange(5) for x in D}))

    previous = [set(), set()]
    for j, blocks in enumerate(levels):
        current = []
        for i, (r, seq, basis, goal) in enumerate(sides):
            D, Y, old, active, cert, times = data[i]
            excluded = data[1-i][4] | previous[1-i]
            Z = {d for d in D if times[d] > j}
            K = {y for U in blocks for y in Y-U-excluded if active[y] & (U-Z)}
            new = set()
            full = set()
            for U in blocks:
                rows = (U & D)-Z
                forced = old | (D-rows)
                target = scan(r, forced, [x for x in seq if x in Y | rows])
                plain = scan(r, old | (D-U), [x for x in seq if x in Y | (D & U)])
                assert target <= plain
                assert len(plain-target) == len(U & Z)
                keep = previous[i] & U
                assert keep <= target
                pool = ((Y & U) | rows | K)-excluded-keep
                answer = keep | scan(r, forced | keep, [x for x in seq if x in pool])
                assert answer == target, (i,j,U,D,old,Z,K,excluded,answer,target)
                new |= answer & U
                full |= plain & U
            assert previous[i] <= new <= full <= goal
            assert len(full-new) <= len(Z)
            current.append(new)
        previous = current
    assert previous[0] | data[0][2] == opt
    assert previous[1] | data[1][2] == E-opt


if __name__ == '__main__':
    rng = Random(4711)
    E = list(range(8))
    count = 0
    for j in range(16):
        cols = [rng.randrange(16) for _ in E]
        rank = vamos if j % 2 else lambda W: len(greedy(cols, (), W))
        perm = rng.sample(E, 8)
        B = scan(rank, set(), rng.sample(E, 8))
        seq = rng.sample(E, 8)
        levels = [[set(perm[i:i+s]) for i in range(0, 8, s)] for s in (1, 2, 4, 8, 8)]
        for A in subsets(E):
            verify(rank, seq, B, A, levels, rng)
            count += 1
    print(count, 'paired runs on binary and Vamos matroids, all anchors per instance')
