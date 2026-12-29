"""Check the forest charge on every binary fundamental graph up to 3 by 3."""
from itertools import product


def components(n, edges, removed):
    comp = list(range(n))
    for u, v in edges:
        if u not in removed and v not in removed:
            a, b = comp[u], comp[v]
            comp = [a if x == b else x for x in comp]
    return comp


def test(cols):
    n = 3 + len(cols)
    edges = [(j+3, i) for j, col in enumerate(cols) for i in range(3) if col >> i & 1]
    forest = []
    for e in reversed(edges):
        c = components(n, forest, set())
        if c[e[0]] != c[e[1]]:
            forest.append(e)
    full = components(n, edges, set())
    tree = components(n, forest, set())
    assert all(
        (full[i] == full[j]) ==
        (tree[i] == tree[j])
        for i in range(n) for j in range(n))
    count = 0
    for mask in range(1, 1 << len(cols)):
        block = {3+j for j in range(len(cols)) if mask >> j & 1}
        remaining = components(n, edges, block)
        bill = sum(u in block for u, _ in forest)
        for x in block:
            # Only components touched by x join it when it is put back.
            incident = {remaining[v] for u, v in edges if u == x}
            restored = components(n, edges, block - {x})
            inside = {remaining[v] for v in range(n)
                      if v not in block and restored[v] == restored[x]}
            assert inside == incident
            assert len(inside) <= bill
            count += 1
    return count


if __name__ == '__main__':
    print(sum(test(c) for k in range(1, 4) for c in product(range(8), repeat=k)),
          'marked blocks checked')
