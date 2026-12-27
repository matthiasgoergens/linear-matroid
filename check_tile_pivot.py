"""Binary tile replacement. Greedy scans stand in for the batched solver."""
from itertools import permutations, product
from random import Random
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(cols, layout, order, exhaustive=False):
    n = len(cols)
    E = frozenset(layout)
    B = greedy(cols, (), layout)
    assert all(cols[i] == 1 << i for i in B)
    X = E - B
    out = list(cols)
    modified = 0
    size = 2
    while size < 2*n:
        area = squares = 0
        free = set()
        for pos in range(0, n, size):
            w = layout[pos:pos+size]
            R = B.intersection(w[:size//2])
            C = X.intersection(w[size//2:])
            free.update(R | C)
            selected = greedy(cols, B-R, [i for i in order if i in R | C])
            Y, Z = R-selected, C & selected
            assert len(Y) == len(Z)
            squares += len(Z)**2
            area += sum(map(layout.index, Z))-sum(map(layout.index, Y))
            mask = sum(1 << i for i in R)
            pivot = sum(1 << i for i in Y)
            span = {0: 0}
            for z in Z:
                span.update({a ^ (cols[z] & pivot): b ^ (cols[z] & mask)
                             for a, b in span.items()})
            assert len(span) == 2**len(Z)
            for x in C:
                old = out[x]
                out[x] = (old & ~mask) | span[cols[x] & pivot]
                modified += old != out[x]
                for b in R:
                    assert order.index(b) < order.index(x) or not ((old ^ out[x]) >> b & 1)
        g = (B-free) | greedy(cols, B-free, [i for i in order if i in free])
        assert squares <= area <= sum(map(layout.index, g))-sum(map(layout.index, B))
        size *= 2
    for S in (subsets(E) if exhaustive else [E]):
        seq = [i for i in order if i in S]
        assert greedy(cols, B-S, seq) == greedy(out, B-S, seq)
    return modified


if __name__ == '__main__':
    rng = Random(941)
    runs = changes = 0
    for a in product(range(8), repeat=2):
        cols = [1, 2, 4, *a]
        for order in permutations(range(5)):
            changes += check(cols, list(range(5)), order, True)
            runs += 1
    for _ in range(1000):
        n = rng.randrange(2, 45)
        layout = list(range(n))
        rows = {i for i in layout if rng.randrange(2)}
        mask = sum(1 << i for i in rows)
        cols = [1 << i if i in rows else rng.randrange(1 << i) & mask for i in layout]
        changes += check(cols, layout, rng.sample(layout, n))
        runs += 1
    print(runs, 'instances,', changes, 'column updates changing an entry')
