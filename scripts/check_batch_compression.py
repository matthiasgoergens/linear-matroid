"""Exhaustive binary checks and two families separating batch rules."""
from itertools import permutations, product
from check_release_screen import subsets


def insert(basis, col):
    while col:
        pivot = col.bit_length()
        if pivot not in basis:
            basis[pivot] = col
            return True
        col ^= basis[pivot]
    return False


def greedy(cols, order, contracted, keep):
    basis = {}
    for x in contracted:
        insert(basis, cols[x])
    return {x for x in order if x in keep - contracted and insert(basis, cols[x])}


def trial(cols, order, rows, sample, scan, assisted=False):
    v = set(order) - rows
    g = greedy(cols, order, set(), rows | v) & v
    h = greedy(cols, order, set(), rows | sample) & v

    def miss(y, seeds):
        basis = {}
        for x in seeds | (rows & set(order[:order.index(y)])):
            insert(basis, cols[x])
        return insert(basis, cols[y])

    batch = {x for x in v if miss(x, h)}
    z = set()
    for x in scan:
        if x in batch and miss(x, z | (h if assisted else set())):
            z.add(x)
    assert all(not miss(x, h | z) for x in v)
    rest = greedy(cols, order, z, rows | v) & v
    if not assisted:
        assert all(not miss(x, z) for x in batch)
        assert rest <= g - batch
    local = greedy(cols, order, set(), rows | batch) & v
    return len(batch), len(batch & g), len(local), len(z), len(g - rest)


def chain(k):
    # Rows e, then z. Outsiders g, h, x.
    cols = [1 << i for i in range(2*k)]
    e, z, g, h = [list(range(i*k, (i+1)*k)) for i in range(4)]
    cols += cols[k:]
    cols += [cols[a] ^ cols[b] for a, b in zip(e, z)]
    x = list(range(4*k, 5*k-1))
    cols += [cols[a] ^ cols[b] for a, b in zip(h, g[1:])]
    order = g + [u for pair in zip(e, x) for u in pair] + [e[-1]] + h + z
    args = cols, order, set(e+z), set(h), x+g
    assert trial(*args, True) == (2*k-1, k, k, k, 1)
    assert trial(*args) == (2*k-1, k, k, 2*k-1, k)


def inflated(k):
    rows = list(range(2*k+1))
    e = rows[:k]
    g = list(range(2*k+1, 3*k+2))
    x = list(range(3*k+2, 4*k+2))
    units = [1 << i for i in rows]
    cols = units + units[k:] + [units[i] ^ units[k] ^ units[k+i+1] for i in e]
    order = g[1:] + e + [g[0]] + x + rows[k:]
    # Collapse parallel copies to their presence indicators.
    for extra in subsets([g[0]] + x):
        expected = (0,)*5 if extra else (k+1, 1, k+1, k+1, 1)
        assert trial(cols, order, set(rows), set(g[1:]) | extra, g+x) == expected


if __name__ == '__main__':
    for k in range(2, 9):
        chain(k)
        inflated(k)
    print('Assisted chain and inflated local rank checked through k=8')
    count = 0
    for extra in product(range(4), repeat=3):
        for order in permutations(range(5)):
            for sample in subsets(range(2, 5)):
                for scan in permutations(set(range(2, 5))-sample):
                    trial([1, 2, *extra], order, {0, 1}, sample, scan)
                    count += 1
    print(count, 'binary sample and scan cases passed')
