"""Test rank bounds on the binary merge tree of a laminar relaxation."""
from random import Random

from check_boundary import greedy
from check_laminar_screen import check, hierarchy


def clusters(root, tight, h):
    """Combining whole tight children, then direct winners, then direct rejects."""
    children = {a: [] for a in tight}
    for a in tight:
        if a != root:
            children[min((b for b in tight if a < b), key=len)].append(a)

    def visit(a):
        direct = a.difference(*children[a])
        pieces = children[a] + [frozenset([x]) for x in
                                sorted(direct & h) + sorted(direct - h)]
        acc = frozenset()
        for piece in pieces:
            if piece in children[a]:
                yield from visit(piece)
            else:
                yield piece
            assert acc.isdisjoint(piece)
            if acc:
                yield acc | piece
            acc |= piece
        assert acc == a

    yield from visit(root)


def verify(cols, order, nodes):
    def rank(labels):
        return len(greedy(cols, (), labels))

    e = frozenset(order)
    h, g, _, _ = check(cols, order, nodes, exhaustive=False)
    k = len(h) - rank(h)
    tight = [a for a in nodes if len(a & h) == rank(a)]
    pos = {x: i for i, x in enumerate(order)}

    def attained(parts, a):
        # Order H before rejects within each block. Check the relaxed
        # answer by rerunning the quota algorithm on this new order.
        extension = [x for part in parts for x in sorted(part, key=lambda y: y not in h)]
        assert len(extension) == len(set(extension)) == len(e)
        relaxed = set()
        for x in extension:
            if all(len(relaxed & b) < caps[b] for b in nodes if x in b):
                relaxed.add(x)
        assert relaxed == h
        return len(a & greedy(cols, (), extension))

    caps = {b: rank(b) for b in nodes}
    tree = list(clusters(e, tight, h))
    assert len(tree) == len(set(tree)) == 2 * len(e) - 1
    assert tree[-1] == e
    for a in tree:
        deficit = rank(a) - len(a & g)
        if len(a) == 1 and not a & h:
            assert 0 <= deficit <= 1
            continue
        f = h.union(*(b for b in tight if a.isdisjoint(b)))
        assert rank(a) + rank(f - a) <= len(h)
        assert all(pos[x] < pos[y] for x in h & a for y in e - a - f)
        bound = rank(a) + rank(f - a) - rank(f) + rank(e - (a - h)) - rank(e)
        assert 0 <= deficit <= bound <= k
        assert attained([a, e - a], a) == rank(a)
        assert attained([f - a, h & a, e - a - f, a - h], a) == rank(a) - bound
    return len(e) - 1, bool(k)


if __name__ == '__main__':
    rng = Random(892)
    internal = positive = 0
    for _ in range(3000):
        n = rng.randint(1, 32)
        size = 1 << rng.randint(0, n)
        cols = [rng.randrange(size) for _ in range(n)]
        nodes = list(hierarchy(rng, rng.sample(range(n), n)))
        merges, nonzero = verify(cols, rng.sample(range(n), n), nodes)
        internal += merges
        positive += nonzero
    print('3000 binary cases,', positive, 'with positive nullity,', internal, 'internal cuts')
