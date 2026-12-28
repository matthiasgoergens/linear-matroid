"""Check a greedy composition through interchangeable parent slots.

Run python3 scripts/check_ports.py. Rank tables index subsets by bit masks.
An order is a tuple of singleton masks, highest priority first.
"""
from itertools import combinations, permutations
from random import Random


def graphic(edges, extras):
    """On four vertices delete extras for L, contract them for Q."""
    def rank(selected):
        components = list(range(4))
        for a, b in selected:
            u, v = components[a], components[b]
            components = [u if c == v else c for c in components]
        return 4 - len(set(components))

    initial = rank(extras)
    return tuple(rank(extras + tuple(e for i, e in enumerate(edges) if mask >> i & 1))
                 - initial for mask in range(1 << len(edges)))


def parent(g, group_cap, total_cap):
    # The three low bits are private. Private 0 competes with all g slots.
    # Private 1 and 2 share a single place. Both groups have a joint cap.
    def rank(mask):
        left = (mask & 1) + (mask >> 3).bit_count()
        right = int(bool(mask & 6))
        return min(total_cap, min(group_cap, left) + right)

    return [rank(mask) for mask in range(8 << g)]


def expand(q, large, p):
    # Child bits are low, then three private bits. Parent slots start at bit 3.
    result = []
    for private in range(8):
        for low, high in zip(q, large):
            slots = (1 << (high - low)) - 1
            result.append(low + p[private | slots << 3])
    return result


def check_rank(rank):
    """Zero normalisation, unit increments and submodularity on each square."""
    assert rank[0] == 0
    bits = [1 << i for i in range(len(rank).bit_length() - 1)]
    for x, value in enumerate(rank):
        available = [i for i in bits if not i & x]
        for i in available:
            assert rank[x | i] - value in (0, 1)
        for i, j in combinations(available, 2):
            assert rank[x | i] + rank[x | j] >= value + rank[x | i | j]


def greedy(rank, order):
    prefix = selected = 0
    for bit in order:
        if rank[prefix | bit] > rank[prefix]:
            selected |= bit
        prefix |= bit
    return selected


def check_orders(q, large, p, expanded, orders):
    n = len(q).bit_length() - 1
    g = large[-1] - q[-1]
    slots = tuple(1 << (i + 3) for i in range(g))
    assignments = tuple(permutations(slots))
    cases = 0
    for order in orders:
        child = [bit for bit in order if bit < 1 << n]
        forced = greedy(q, child)
        upper = greedy(large, child)
        assert upper & forced == forced
        live = [bit for bit in child if bit & upper and not bit & forced]
        assert len(live) == g
        target = greedy(expanded, order)
        for assignment in assignments:
            # A slot inherits the priority of its assigned live child.
            mapping = dict(zip(live, assignment))
            mapping.update({1 << (n + i): 1 << i for i in range(3)})
            winners = greedy(p, (mapping[x] for x in order if x in mapping))
            decoded = forced | sum(x for x, bit in mapping.items() if winners & bit)
            assert decoded == target
            cases += 1
    return cases


def run():
    rng = Random(38391)
    k4 = tuple(combinations(range(4), 2))
    cycle = ((0, 1), (1, 2), (2, 3), (3, 0))
    for edges in (cycle, k4):
        large = graphic(edges, ())
        # Extra edges may be parallel copies. Keep one copy of each rank table.
        quotients = {graphic(edges, extras) for k in range(7)
                     for extras in combinations(k4, k)}
        bits = [1 << i for i in range(len(edges) + 3)]
        orders = (list(permutations(bits)) if edges == cycle else
                  [rng.sample(bits, len(bits)) for _ in range(500)])
        tables = cases = 0
        for q in sorted(quotients):
            g = large[-1] - q[-1]
            for group, total in ((1, 2), (2, 2), (3, 3)):
                p = parent(g, group, total)
                expanded = expand(q, large, p)
                check_rank(expanded)
                tables += 1
                cases += check_orders(q, large, p, expanded, orders)
        print(f"{len(edges)} edges: {tables} rank tables, {len(orders)} orders, "
              f"{cases} greedy checks over all slot bijections")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    run()
