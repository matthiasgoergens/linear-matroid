"""Exercise the two-endpoint algorithm. Direct scans replace batched maxima."""
from itertools import combinations
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from check_local_transfer import layers
from predecessor_forest import compress


def run(M, B, pools, seq, d, s, rng):
    """Only the original rank, public data and price comparisons are used."""
    price = {x: i for i, x in enumerate(seq)}
    less = lambda x, y: price[x] < price[y]
    pivots, dropped, shared = set(), set(), set()
    waiting, saved = set(pools), {}
    while waiting:
        left = B - dropped
        requests = {}
        for x in list(waiting):
            D = shared | pools[x]
            # Every previously failed column is later than all earlier pivots.
            assert all(less(y, x) for y in D | pivots)
            base = pivots | dropped | D
            rank = lambda a: M(base | a) - M(base)
            cheap, q = layers(rank, left, x, price, 2*(d+1), include=True)
            assert len(q) <= (2*(d+1)+1) * ((len(pivots)+1)*(s+1)+d)
            for j in range(3):
                if any(rank(cheap | set(t) | {x}) == rank(cheap | set(t))
                       for t in combinations(q, j)):
                    saved[x] = cheap | D
                    waiting.remove(x)
                    break
            else:
                requests[x] = q
        if waiting:
            x = min(waiting, key=price.get)
            waiting.remove(x)
            pivots.add(x)
            shared.update(pools[x])
            dropped.update(requests[x])
            assert len(pivots) <= 3*d

    frozen = pivots | dropped
    rows = B - dropped
    rank = lambda a: M(frozen | a) - M(frozen)
    deps = {x: saved.get(x, set()) - frozen for x in set(seq)-frozen}
    found = compress(rank, rows, deps, less, rng)
    assert found is not None
    # Reversed dual greedy on the short list, then complete in the original.
    dual = lambda a: len(a) + rank(found - a) - rank(found)
    rejected = set()
    while len(rejected) < len(found)-rank(found):
        rejected.add(max((x for x in found-rejected if dual(rejected | {x}) >
                          len(rejected)), key=price.get))
    result = found - rejected
    assert len(result) == M(set(seq)) - M(frozen)
    while len(result) < M(set(seq)):
        result.add(min((x for x in set(seq)-result if M(result | {x}) >
                        len(result)), key=price.get))
    assert result == scan(M, set(), seq)
    return len(pivots)


def check(M, N, B, pools, seq, rng):
    # Compute the promise parameters independently, outside the solver.
    pos = {x:i for i, x in enumerate(seq)}
    s = 0
    for x, pool in pools.items():
        low = {b for b in B if pos[b] < pos[x]}
        s = max(s, N(low | pool) - N(low))
        assert all(pos[y] < pos[x] for y in pool)
        assert any(N(low | pool | set(t)) == N(low | pool | set(t) | {x})
                   for t in combinations(B, 2))
    return run(M, B, pools, seq, M(B)-N(B), s, rng)


def main():
    rng = Random(5321)
    # Two failures for one unit of defect. The second consumes hidden rows.
    r = 16
    u = (1 << r)-1
    data = [1 << i for i in range(r)] + [u ^ 3, u ^ 12]
    ext = binary(data + [u])
    assert check(binary(data), lambda a: ext(a | {r+2})-1, set(range(r)),
                 {r:set(), r+1:set()}, [r,r+1]+list(range(r)), rng) == 2

    # The parent suffices along a long chain even with an unknown projection.
    r = 128
    noise = sum(1 << j for j in range(0, r, 2))
    data = [1 << i for i in range(r)] + [
        ((1 << (i+1))-1) ^ (noise if i % 3 else 0) for i in range(r)]
    chain = {x: {x-1} if x > r else set() for x in range(r, 2*r)}
    run(binary(data), set(range(r)), chain, list(chain)+list(range(r)), 1, 1, rng)

    rng = Random(5321)
    pivots = 0
    for _ in range(500):
        r, m = rng.randrange(4, 13), 12
        B, cols = set(range(r)), set(range(r, r+m))
        seq = rng.sample(range(r+m), r+m)
        data = [1 << i for i in range(r)] + [0]*m
        noise = [rng.randrange(1, 1 << r) for _ in range(rng.randrange(3))]
        pools, past = {}, []
        for x in seq:
            if x in cols:
                pools[x] = set(rng.sample(past, rng.randrange(len(past)+1)))
                for y in list(pools[x]) + rng.sample(range(r), 2):
                    data[x] ^= data[y]
                for v in noise:
                    if rng.randrange(2):
                        data[x] ^= v
                past.append(x)
        ext = binary(data + noise)
        C = set(range(r+m, len(data)+len(noise)))
        pivots += check(binary(data), lambda a: ext(a | C)-ext(C), B, pools, seq, rng)
    for _ in range(500):
        seq = rng.sample(range(8), 8)
        B = scan(vamos, set(), rng.sample(range(8), 8))
        C = set(rng.sample(range(8), 2))
        pools = {x: set(seq[:i])-B for i,x in enumerate(seq) if x not in B}
        pivots += check(vamos, lambda a: vamos(a | C)-2, B, pools, seq, rng)
    print('1000 random instances,', pivots, 'pivots, plus two failures and a 128-column chain')


if __name__ == '__main__':
    main()
