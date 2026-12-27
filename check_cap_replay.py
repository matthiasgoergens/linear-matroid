"""Test pivot replay and two-orientation charging of actual sampled reports."""
from itertools import permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def solve(rank, frozen, B, order):
    G = scan(rank, frozen, order)
    chosen = set()
    rows = set(B)
    while True:
        swap = next(((x, b) for x in order if x not in B and x not in chosen
                     for b in reversed(order) if b in rows and order.index(x) < order.index(b)
                     and rank(frozen | chosen | (rows-{b}) | {x}) == len(frozen)+len(B)), None)
        if swap is None:
            break
        x, b = swap
        rows.remove(b)
        chosen.add(x)
    assert rows | chosen == G
    return frozenset(G)


def report(rank, B, order, levels, t):
    for depth in reversed(range(len(levels))):
        S = levels[depth]
        H = solve(rank, B-S, B & S, [x for x in order if x in S])
        if len(H-B) > t:
            U = frozenset(sorted((B & S)-H)[:t+1])
            W = frozenset(sorted(H-B)[:t+1])
            a = solve(rank, B-U, U, [x for x in order if x not in B-U])
            b = solve(rank, frozenset(), B, [x for x in order if x in B | W])
            assert len(a-B) == len(B-b) == t+1
            errors = (B & S) ^ H
            return (depth, H, a, b), errors | a | (B-b)
    return (None, H), B ^ H


def check(rank, B, order, rng):
    levels = [frozenset(order)]
    while levels[-1]:
        levels.append(frozenset(x for x in levels[-1] if rng.randrange(2)))
    t = rng.randrange(3)
    base, err = report(rank, B, order, levels, t)
    count = 0
    for i in range(0, len(order)-1, 2):
        flip = list(order)
        flip[i], flip[i+1] = flip[i+1], flip[i]
        other, err2 = report(rank, B, flip, levels, t)
        if base != other:
            assert {flip[i], flip[i+1]} & (err | err2)
            count += 1
    return count


if __name__ == '__main__':
    rng = Random(119)
    changed = 0
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            changed += check(table.__getitem__, frozenset(range(3)), order, rng)
    for _ in range(400):
        B = frozenset(scan(vamos, frozenset(), rng.sample(range(8), 8)))
        changed += check(vamos, B, rng.sample(range(8), 8), rng)
    print(changed, 'changed reports, 7680 binary and 400 Vamos cases')
