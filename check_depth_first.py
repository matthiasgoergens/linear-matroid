"""Greedy transversal scans for the hypercube in DEPTH_FIRST.md."""
from collections import Counter
from itertools import product
from math import comb
from random import Random


def dfs(h, flips):
    def visit(v, j):
        if j == 0:
            yield v
            return
        first = next(flips)
        for bit in (first, 1-first):
            yield from visit(2*v+bit, j-1)
    return list(visit(0, h))


def scan(h, order):
    # One label per matching attempt. Slots are unoriented cube edges.
    matching = {}
    def insert(v, seen):
        for j in range(h):
            w = v ^ (1 << j)
            edge = min(v, w), max(v, w)
            if edge in seen:
                continue
            seen.add(edge)
            if edge not in matching or insert(matching[edge], seen):
                matching[edge] = v
                return True
        return False

    gains = Counter()
    score = 0
    for v in order:
        won = [insert(v, set()) for _ in range(h)]
        score += sum(won[h//2:])
        gains[sum(won)] += 1
    assert len(matching) == h * (1 << (h-1))
    return score, gains


if __name__ == '__main__':
    rng = Random(10841)
    for h in (2, 4, 6, 8):
        n = 1 << h
        optimum = h*n//4
        order = sorted(range(n), key=lambda v: v.bit_count() % 2)
        assert scan(h, order)[0] == optimum
        patterns = (product((0, 1), repeat=n-1) if h <= 4 else
                    (iter(rng.choices((0, 1), k=n-1)) for _ in range(20)))
        count = 0
        for flips in patterns:
            score, gains = scan(h, dfs(h, iter(flips)))
            assert gains == {j: comb(h, j) for j in range(h+1)}
            assert score*n == optimum*comb(h, h//2)
            count += 1
        print(f'h={h}   scans={count}   DFS={score}   optimum={optimum}')
