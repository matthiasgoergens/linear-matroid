"""Build small binary lattice lifts and verify actual greedy decisions."""
from itertools import combinations, product
from random import Random

rng = Random(311)


def greedy(columns, order):
    basis = {}
    answer = set()
    for i in order:
        x = columns[i]
        while x:
            p = x.bit_length()
            if p not in basis:
                basis[p] = x
                answer.add(i)
                break
            x ^= basis[p]
    return answer


def matrix(n, edges):
    cols = [0]*n
    for i, j in edges:
        cols[j] |= 1 << i
    assert all(c.bit_length() == j+1 for j, c in enumerate(cols))
    return [1 << j for j in range(n)]+cols


def verify_blocks(n, b, cols, small, blocks):
    used = {x for _, block in blocks for x in block}
    assert len(used) == 2*b*len(blocks)
    order = [i for i in range(n) if i not in used]
    expected = set(order)
    earlier = sum(1 << i for i in order)
    for _, block in sorted(blocks, reverse=True):
        for k, x in enumerate(block):
            projected = sum(1 << block[j] for j in range(b) if small[k] >> j & 1)
            assert cols[x] & ~earlier == projected
        earlier |= sum(1 << x for x in block[:b])
        perm = rng.sample(range(2*b), 2*b)
        order.extend(block[i] for i in perm)
        expected.update(block[i] for i in greedy(small, perm))
    order.extend(i for i in range(n, 2*n) if i not in used)
    assert greedy(cols, order) == expected


def lift(child, b, p, h):
    B = 4*b
    W, H = B*p*h, 3*B*p*p*h
    n = W*H
    edges = {(i, i) for i in range(n)}
    for t in range(1, p+1):
        for i, j in child:
            for y in range(i, W, b):
                a = y+B*t+j-i
                if a >= W:
                    continue
                dz = B*(2*p*p-t*t)-2*t*(j-i)
                for z in range(H-dz):
                    edges.add((y*H+z, a*H+z+dz))
    cols = matrix(n, edges)
    small = matrix(b, child)
    seen = set()
    for t in range(1, p+1):
        blocks = []
        for y in range(0, W-B*t, b):
            for z in range(2*t*(b-1), H-B*(2*p*p-t*t)):
                rows = [(y+i)*H+z-2*t*i for i in range(b)]
                others = [n+x+B*t*H+B*(2*p*p-t*t) for x in rows]
                block = rows+others
                for pair in combinations(block, 2):
                    assert pair not in seen
                    seen.add(pair)
                blocks.append((2*t*y+z, block))
        assert len(blocks)*b*h >= n*(h-2)
        if h >= 4:
            # These fixed queries must recover the unknown direction
            # from the actual priority order of the row groups.
            prices = {x: -score for score, block in blocks for x in block}
            z0 = B*p
            assert sum(prices[B*H+z0] < prices[z0+2*B*u-1]
                       for u in range(1, p+1)) == t
        verify_blocks(n, b, cols, small, blocks)
    print('lift', b, p, h, 'labels', 2*n, 'tested internal pairs', len(seen))


def shifts():
    d, q, side, height = 2, 2, 5, 21
    C = d*q*q+1
    points = list(product(range(side), range(side), range(height)))
    idx = {x: i for i, x in enumerate(points)}
    n = len(points)
    edges = {(i, i) for i in range(n)}
    groups = {}
    for v in product(range(1, q+1), repeat=d):
        dz = C-sum(i*i for i in v)
        group = []
        for i, (x, y, z) in enumerate(points):
            dest = (x+v[0], y+v[1], z+dz)
            if dest in idx:
                group.append((i, idx[dest]))
        groups[v] = group
        edges.update(group)
    cols = matrix(n, edges)
    for (a, b), group in groups.items():
        def score(pair):
            x, y, z = points[pair[0]]
            return 2*a*x+2*b*y+z
        rows, others = map(set, zip(*group))
        for trial in range(10):
            order = [i for i in range(n) if i not in rows]
            expected = set(order)
            for i, j in sorted(group, key=score, reverse=True):
                first, last = (i, n+j) if rng.randrange(2) else (n+j, i)
                order.extend([first, last])
                expected.add(first)
            order.extend(n+j for j in range(n) if j not in others)
            assert greedy(cols, order) == expected
    print('directions', len(groups), 'shift edges', len(edges)-n)


def field_lift():
    # Prime field of order 3. The matroid is still over the binary field.
    p = 3
    b = 2
    child = [(0, 0), (0, 1), (1, 1)]
    small = matrix(b, child)
    W, H = 7, 19
    n = W*H*b*p

    def group(x, z, t, c):
        return [((x*H+z)*b+i)*p+(c+t*i) % p for i in range(b)]

    edges = {(i, i) for i in range(n)}
    splits = []
    pairs = set()
    for t in range(p):
        v = t+1
        dz = 10-v*v
        blocks = []
        for x, z, c in product(range(W-v), range(H-dz), range(p)):
            rows = group(x, z, t, c)
            others = group(x+v, z+dz, t, c)
            edges.update((rows[i], others[j]) for i, j in child)
            block = rows+[n+j for j in others]
            blocks.append((2*v*x+z, block))
            for pair in combinations(block, 2):
                assert pair not in pairs
                pairs.add(pair)
        splits.append(blocks)
    cols = matrix(n, edges)
    for blocks in splits:
        verify_blocks(n, b, cols, small, blocks)
    print('field lift labels', 2*n, 'tested internal pairs', len(pairs))


if __name__ == '__main__':
    shifts()
    lift([(0, 0)], 1, 3, 2)
    lift([(0, 0), (0, 1), (1, 1)], 2, 2, 2)
    lift([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)], 3, 2, 2)
    lift([(0, 0)], 1, 3, 4)
    lift([(0, 0), (0, 1), (1, 1)], 2, 2, 4)
    field_lift()
