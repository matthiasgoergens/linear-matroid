"""Test the two-spacer minor by literal GF(2) pivots on [I | A]."""
from collections import deque
from itertools import product
from random import Random


def paths(d, s):
    r = len(d)
    adj = [[] for _ in range(r+s)]
    for i, row in enumerate(d):
        for j in range(s):
            if row >> j & 1:
                adj[i].append(r+j)
                adj[r+j].append(i)
    ans = {}
    for i in range(r):
        todo = deque([[i]])
        seen = {i}
        while todo:
            path = todo.popleft()
            x = path[-1]
            if x >= r:
                ans[i, x-r] = (path[::2], [a-r for a in path[1::2]])
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    todo.append(path+[y])
        if len(seen) != r+s:
            return {}
    return ans


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def triangular(d, c, s, n):
    return [d[i] << (s*a) | sum(c[i] << (s*b) for b in range(a+1, n))
            for a in range(n) for i in range(len(d))]


def eliminate(d, c, s, rows, cols, keep=3, gap=2):
    r = len(d)
    n = (keep-1)*(gap+1)+1
    matrix = triangular(d, c, s, n)
    for a in range(n):
        if a % (gap+1) == 0:
            continue
        for i, j in zip(rows, cols):
            pivot = a*r+i
            bit = 1 << (a*s+j)
            assert matrix[pivot] & bit
            for b in range(len(matrix)):
                if b != pivot and matrix[b] & bit:
                    matrix[b] ^= matrix[pivot]
    return [sum(((row >> (s*b*(gap+1))) & ((1 << s)-1)) << (s*b)
                for b in range(keep))
            for a, row in enumerate(matrix) if (a//r) % (gap+1) == 0]


def test(d, c, s, routes):
    rows, cols = min((pair for (i, j), pair in routes.items() if c[i] >> j & 1),
                     key=lambda pair: len(pair[0]))
    v = 0
    for i in rows:
        v ^= c[i]
    mask = sum(1 << j for j in cols)
    assert v & mask == 1 << cols[-1]
    new = [x ^ v if (x & mask).bit_count() % 2 else x for x in c]
    assert rank(new) == rank(c)-1
    assert eliminate(d, c, s, rows, cols) == triangular(d, new, s, 3)
    return len(rows)


if __name__ == '__main__':
    count = 0
    longest = 0
    for d in product(range(8), repeat=3):
        routes = paths(d, 3)
        if routes:
            for c in product(range(8), repeat=3):
                if any(c):
                    longest = max(longest, test(d, c, 3, routes))
                    count += 1
    print('connected 3 by 3 cases', count, 'longest selected path in rows', longest)
    rng = Random(131)
    for _ in range(2000):
        r, s = rng.randint(1, 9), rng.randint(1, 9)
        while True:
            d = [rng.getrandbits(s) for _ in range(r)]
            routes = paths(d, s)
            if routes:
                break
        c = [rng.getrandbits(s) for _ in range(r)]
        if any(c):
            test(d, c, s, routes)
    # A single spacer need not make the remaining rectangles identical.
    # Use a path of length three between the first row and second column.
    d, c = [1, 3, 6, 4], [2, 4, 1, 0]
    i, j = paths(d, 3)[0, 1]
    result = eliminate(d, c, 3, i, j, gap=1)
    assert any((x >> 3 & 7) != (x >> 6 & 7) for x in result[:len(d)])
    print('random rectangular checks and single-spacer counterexample passed')
