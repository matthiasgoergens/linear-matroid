"""Audit prefix pivots over GF(2), then run a reduced branching hierarchy."""
from itertools import permutations, product
from math import factorial


def greedy(order, cols):
    pivots = {}
    winners = []
    for i in order:
        x = cols[i]
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                winners.append(i)
                break
            x ^= pivots[j]
    return set(winners)


def good(A, order):
    # Directly test the ranks after removing every prefix of cheap units.
    h = len(A)
    cols = list(A) + [1 << j for j in range(h)]
    for i in range(1, h+1):
        prefix = list(range(h+i, 2*h)) + list(order[:i])
        if len(greedy(prefix, cols)) != h:
            return False
    return True


def find(h):
    best = []
    total = 0
    for A in product(range(2**h), repeat=h):
        allowed = [p for p in permutations(range(h)) if good(A, p)]
        total += len(allowed)
        if len(allowed) > len(best):
            matrix, best = A, allowed
    assert total == factorial(h) * 2**(h*h-h)
    print(h, total, len(best))
    return matrix, best


def tree(A, orders):
    # Two children per internal node, supported on disjoint coordinates.
    h = len(A)
    width = h + 1
    nodes = {}
    cols = {}
    fixed, cheap, reservoir, late = [], [], [], []
    groups = len(orders)
    for i, p in enumerate(orders):
        shift = width*i
        pad = ('p', i)
        fixed.append(pad)
        cols[pad] = 1 << (shift+h)
        for j in range(h):
            u, a = ('u', i, j), ('a', i, j)
            cheap.append(u)
            cols[u] = cols[pad] ^ (1 << (shift+j))
            cols[a] = A[j] << shift
        reservoir.extend(('a', i, j) for j in p)

    def build(start, size, t):
        base = {('p', i) for i in range(start, start+size)}
        base.update(('a', i, j) for i in range(start, start+size) for j in range(h))
        if t == h:
            return base
        block = build(start, size//2, t+1) | build(start+size//2, size//2, t+1)
        z = ('z', start, t)
        late.append(z)
        cols[z] = 0
        for x in base:
            cols[z] ^= cols[x]
        terminal = {('u', i, t) for i in range(start, start+size)}
        nodes[start, size, t] = block | {z} | terminal
        return nodes[start, size, t]

    build(0, groups, 0)
    assert len(set(cols.values())) == len(cols) and min(cols.values()) > 0
    order = fixed + cheap + reservoir + late
    for (start, size, t), labels in nodes.items():
        win = greedy((x for x in order if x in labels), cols)
        assert len(win) == width*size
        for i in range(start, start+size):
            assert ('p', i) in win
            assert all(('u', i, j) in win for j in range(t, h))
            assert {j for j in range(h) if ('a', i, j) in win} == set(orders[i][:t])
        # The retained reservoir and pads form a basis, and the
        # trigger touches each member in the fundamental graph.
        B = [x for x in labels if x[0] in ('p','a')]
        for x in B:
            assert len(greedy([y for y in B if x != y]+[('z', start, t)], cols)) == len(B)
    return len(nodes)


if __name__ == '__main__':
    for h in range(1, 5):
        A, allowed = find(h)
        runs = [tree(A, [allowed[(i+j) % len(allowed)] for i in range(2**h)])
                for j in range(len(allowed))]
        print('checked nodes', sum(runs))
