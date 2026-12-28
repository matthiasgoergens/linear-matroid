"""Check every suffix rank of the transposed two-forest reduction."""
from itertools import permutations, product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from transpose_forest import solve


def check(rank, rows, seq, rng):
    cols = set(seq) - rows
    D, T = {}, {}
    for i, x in enumerate(seq):
        if x in cols:
            d = {y for y in seq[:i] if rng.randrange(2)}
            t = rows.copy()
            for b in rng.sample(sorted(rows), len(rows)):
                u = d | (t-{b})
                if rank(u | {x}) == rank(u):
                    t.remove(b)
            T[x], D[x] = t, d
    if any(sum(b in t for t in T.values() if len(t) > 1) > 2 for b in rows):
        return (0, 0, 0, 0)
    trace = {}
    ans = solve(rank, rows, T, lambda a,b: seq.index(a) < seq.index(b), rng, trace)
    assert ans == scan(rank, set(), seq)
    for i in range(len(seq)+1):
        suffix = set(seq[i:])
        assert len(trace['rejected'] & suffix) == len(suffix)+rank(set(seq[:i]))-len(rows)
    return (1, int(bool(trace['second'].keys()-trace['first'])),
            int(any(len(t)>2 for t in T.values())),
            int(any(rank((D[x]&rows) | T[x] | {x}) > rank((D[x]&rows) | T[x]) for x in T)))


def main():
    rng = Random(357)
    counts = []
    for data in product(range(4), repeat=4):
        rank = binary(data)
        for order in permutations(range(4)):
            counts.append(check(rank, scan(rank,set(),range(4)),order,rng))
    for _ in range(5000):
        seq = rng.sample(range(8),8)
        rows = scan(vamos,set(),rng.sample(range(8),8))
        counts.append(check(vamos,rows,seq,rng))
        rank = binary([1 << i for i in range(6)]+[rng.randrange(64) for _ in range(4)])
        counts.append(check(rank,set(range(6)),rng.sample(range(10),10),rng))
    print('tested, redirected, large support, used predecessor:', *map(sum,zip(*counts)))


if __name__ == '__main__':
    main()
