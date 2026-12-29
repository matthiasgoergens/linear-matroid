"""Complementary orders for two equal packets and an arbitrary row witness."""
from itertools import combinations, product
from random import Random

from check_boundary import greedy
from check_hidden_packets import exchanges
from check_packet_greedy import subsets
from check_split_forest import dsu


def check(cols, basis, rows, suspended, rng=None):
    n = len(cols)
    half = n // 2
    ids = set(range(n))
    fixed = basis - rows
    active = ids - fixed - suspended
    find, join = dsu(n)
    for x, y in exchanges(lambda t: len(greedy(cols, (), t)), ids, basis):
        if x in rows and y not in suspended and x // half >= y // half:
            join(x, y)

    blocks = [{x for x in ids if find(x) == r} for r in sorted(set(map(find, ids)))]
    local = set()
    for part in blocks:
        if part <= active:
            local.update(greedy(cols, basis - part, sorted(part)))
    assert len(local) == len(rows)

    # Each block-packet intersection stays intact. Omitted labels are singletons.
    pieces = [(x // half, find(x)) for x in range(n)]
    keys = sorted(set(pieces))
    masks = (product(range(2), repeat=len(keys)) if rng is None else
             [rng.choices(range(2), k=len(keys))])
    count = 0
    for mask in masks:
        side = dict(zip(keys, mask))
        orders = [[], []]
        deficit = 0
        for start in (0, half):
            packet = range(start, start + half)
            groups = [[i for i in packet if side[pieces[i]] == b] for b in (0, 1)]
            deficit += 2 * len(greedy(cols, range(start), packet))
            for b in (0, 1):
                deficit -= len(greedy(cols, range(start), groups[b]))
                orders[b].extend(groups[b] + groups[1-b])

        common, shared = set(ids), set(ids)
        for order in orders:
            wins = greedy(cols, (), order)
            common &= wins
            assert greedy(cols, fixed, (i for i in order if i in active)) == local
            restored = greedy(cols, fixed, (i for i in order if i not in fixed))
            assert len(restored) == len(rows)
            assert restored <= wins and restored <= local | suspended
            shared &= restored
        assert len(common) == deficit
        assert shared <= common and len(shared) >= len(rows) - len(suspended)
        assert len(rows) <= len(suspended) + deficit
        count += 1
    return count


if __name__ == '__main__':
    # Every binary representation with a distinguished basis in identity coordinates.
    ids = set(range(4))
    total = 0
    for r in range(5):
        for chosen in combinations(range(4), r):
            basis = set(chosen)
            others = ids - basis
            for vectors in product(range(1 << r), repeat=len(others)):
                cols = dict(zip(sorted(others), vectors))
                cols.update({x: 1 << k for k, x in enumerate(chosen)})
                for s, j in product(subsets(basis), subsets(others)):
                    total += check(cols, basis, s, j)
    rng = Random(19425)
    for _ in range(5000):
        n = 2 * rng.randrange(3, 13)
        r = rng.randrange(1, n)
        cols = [rng.getrandbits(r) for _ in range(n)]
        basis = greedy(cols, (), rng.sample(range(n), n))
        rows = {x for x in basis if rng.random() < .8}
        suspended = {x for x in set(range(n)) - basis if rng.random() < .2}
        check(cols, basis, rows, suspended, rng)
    print(total, 'exhaustive cases and 5000 random cases passed')
