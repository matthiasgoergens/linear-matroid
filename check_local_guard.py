"""Reference scans for guarded pilots and the smaller carried instances."""
from itertools import product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def verify(rank, order, B, anchor, levels, retire, check_plain=True, regional=False):
    E = set(order)
    train = scan(rank, B-anchor, [x for x in order if x not in B-anchor])
    D = B-anchor
    Y = E-D-train
    active = {x: {d for d in D if order.index(x) < order.index(d)
                  and rank(train | (D-{d}) | {x}) == len(B)} for x in Y}
    region = {x: W for W in (levels[-1] if regional else [E]) for x in W}
    base = D
    permanent, inherited = set(), set()
    counts = []
    for j, blocks in enumerate(levels):
        live = {x for x in Y if retire[x] > j}
        entering = {x for x in Y if retire[x] == j and
                    any(x in U and active[x] & region[x] <= U for U in blocks)}
        permanent |= entering
        carried = base | entering
        next_base, next_inherited = set(), set()
        hits = false_alarms = 0
        for U in blocks:
            fixed = train | (D-U)
            keep = inherited & U
            P = permanent & region[next(iter(U))]

            def solve(A, contracted=frozenset()):
                return contracted | scan(rank, fixed | contracted,
                                         [x for x in order if x in A-contracted])

            backbone = solve(carried & U, keep)
            pilot = solve(backbone | live, keep)
            assert backbone == solve((D & U) | P)
            assert pilot == solve((D & U) | P | live)
            assert not (pilot & (permanent-U))
            next_base |= backbone
            next_inherited |= pilot-live
            hits += len(pilot-U)
            if check_plain:
                light = {x for x in Y-U if x in solve((D & U) | P | live | {x})}
                old = {x for x in Y-U if x in solve((D & U) | live | {x})}
                assert solve((D & U) | Y)-U <= light <= old
                assert light & live == pilot-U
                false_alarms += len(light)
        for W in levels[-1] if regional else [E]:
            assert next_base & W == scan(rank, train | (D-W),
                                         [x for x in order if x in W & (D | permanent)])
        assert next_inherited <= next_base
        base, inherited = next_base, next_inherited
        counts.append((hits, false_alarms))
    return counts


def obstruction(k, extra):
    N = k*k
    b = [1 << i for i in range(N)]
    r = [x << N for x in b]
    shared = 1 << (2*N) if extra else 0
    z = [x ^ y ^ shared for x, y in zip(b, r)]
    cols = z + b + [sum(b[j::k]) for j in range(k)]*k + r + ([shared] if extra else [])
    order = list(range(len(cols)))
    B = set(order[N:2*N] + order[3*N:])
    A = set(order[N:2*N])
    block = lambda a, s: {i+d for i in range(a, a+s) for d in (0,N,3*N)}
    levels = [[{i} for i in order]] + [
        [block(a, s) for a in range(0,N,s)] + [set(order[2*N:3*N])] + ([{4*N}] if extra else [])
        for s in (1,k,N)]
    rank = lambda W: len(greedy(cols, (), W))
    out = verify(rank, order, B, A, levels,
                 {x: 1 if x in A else 4 for x in order}, False)
    if extra:
        guarded = verify(rank, order, B, A, levels,
                         {x: 1 if x in A else 4 for x in order}, False, True)
        assert all(h == 0 for h, _ in guarded[1:3])
        assert all(h >= N for h, _ in out[1:3])
    else:
        assert all(h == 0 for h, _ in out[1:])


if __name__ == '__main__':
    rng = Random(5132)
    tests = 0
    for j in range(30):
        E = set(range(8))
        cols = [rng.randrange(16) for _ in E]
        rank = vamos if j % 2 else lambda W: len(greedy(cols, (), W))
        perm = rng.sample(sorted(E), 8)
        B = scan(rank, set(), rng.sample(perm, 8))
        order = rng.sample(perm, 8)
        A = {x for x in E if rng.randrange(2)}
        levels = [[set(perm[i:i+s]) for i in range(0, 8, s)] for s in (1,2,4)]
        for times in product((1,2,3), repeat=8-len(B)):
            train = scan(rank, B-A, [x for x in order if x not in B-A])
            retire = dict(zip(sorted(E-(B-A)-train), times))
            verify(rank, order, B, A, levels, retire)
            verify(rank, order, B, A, levels, retire, regional=True)
            tests += 1
    obstruction(4, False)
    obstruction(4, True)
    print(tests, 'exhaustive retirement schedules across 30 binary and Vamos cases')
