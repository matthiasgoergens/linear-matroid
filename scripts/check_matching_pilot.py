"""Check the alternating search against a single greedy edge scan.
Full scans stand in for the batched set extrema in the comparison bound.
"""
from itertools import product
from random import Random


def greedy(edges):
    left, right, result = set(), set(), set()
    for i, j in edges:
        if i not in left and j not in right:
            result.add((i, j))
            left.add(i)
            right.add(j)
    return result


def search(rows, cols, edges, masks, path=()):
    if not rows or not cols:
        return set()
    if len(path) == 10:
        return greedy(edges)
    sample = rows & masks(path)
    first = [e for e in edges if e[0] in sample]
    second = [e for e in edges if e[0] not in sample]
    def child(r, c, es, bit):
        m = search(c, r, [(j, i) for i, j in es], masks, path + (bit,))
        return {(j, i) for i, j in m}
    m = child(sample, cols, first, 0)
    free = cols - {j for _, j in m}
    pending = {i for i, j in second if j in free}
    return m | child(pending, free, [e for e in second if e[1] in free], 1)


def odds(edges, n):
    missed = matched = 0
    for mask in range(1 << n):
        s = {i for i in range(n) if mask >> i & 1}
        m = greedy(e for e in edges if e[0] in s)
        free = set(range(n)) - {j for _, j in m}
        pending = {i for i, j in edges if i not in s and j in free}
        weight = 3 ** (n-len(s))
        missed += weight * len(pending)
        matched += weight * len(m)
    assert missed <= 3 * matched


if __name__ == '__main__':
    rng = Random(9124)
    for mask in range(512):
        edges = [(i, j) for i, j in product(range(3), repeat=2)
                 if mask >> (3*i+j) & 1]
        for _ in range(10):
            rng.shuffle(edges)
            odds(edges, 3)
    print('5120 exact pilot averages')
    for _ in range(1000):
        a, b = rng.randrange(1, 60), rng.randrange(1, 60)
        rows, cols = set(range(a)), set(range(b))
        p = rng.random() ** 3
        edges = [(i, j) for i, j in product(rows, cols) if rng.random() < p]
        rng.shuffle(edges)
        tape = {}
        def masks(path):
            if path not in tape:
                side = cols if len(path) % 2 else rows
                tape[path] = {x for x in side if rng.randrange(4) == 0}
            return tape[path]
        def schedule(e):
            path = ()
            for d in range(10):
                path += (int(e[d % 2] not in masks(path)),)
            return path
        answer = search(rows, cols, edges, masks)
        order = sorted(edges, key=schedule)
        assert answer == greedy(order)
        left, right = map(set, zip(*answer)) if answer else (set(), set())
        assert len(answer) == len(left) == len(right)
        assert all(i in left or j in right for i, j in edges)
    print('1000 rectangular maximal matchings')
