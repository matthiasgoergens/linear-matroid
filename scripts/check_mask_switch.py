"""Exhaust the possible compensating exchanges on small random instances."""
from itertools import combinations
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, rng):
    labels = list(range(8))
    b, c = (scan(rank, set(), rng.sample(labels, 8)) for _ in range(2))
    blocks = [set() for _ in range(rng.randrange(2, 9))]
    for x in labels:
        rng.choice(blocks).add(x)
    side = set().union(*(d for d in blocks if rng.randrange(2)))
    x = (b-c) & side
    want = (b & side) | (c-side)
    other = (c & side) | (b-side)
    legal = changed = 0
    for transfer in combinations(sorted(c-b), len(x)):
        y = set(transfer)
        p, q = (c-y) | x, (b-x) | y
        if rank(p) != len(p) or rank(q) != len(q):
            continue
        legal += 1
        changed += p != want
        assert p & q == b & c and p | q == b | c
        assert b & side <= p and p-side <= c
        for d in blocks:
            err = len((p ^ want) & d) + len((q ^ other) & d)
            assert err <= abs(len(p & d)-len(q & d)) + abs(len(b & d)-len(c & d))
    assert legal
    return legal, changed


if __name__ == '__main__':
    rng = Random(2391)
    results = [check(vamos if i % 2 else binary([rng.randrange(16) for _ in range(8)]), rng)
               for i in range(10000)]
    print('10000 switches,', sum(n for n,_ in results), 'legal transfers,',
          sum(m for _,m in results), 'differ from target')
