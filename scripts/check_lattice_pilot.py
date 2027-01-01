"""Check the pinned cyclic-flat pilot and its error bound on small matroids.

Masks denote sets of original labels. A vector of copy counts represents
all occurrence subsets with those counts, including partially used blocks.
"""
from itertools import permutations, product
from check_layer_walk import bits, families, subsets


def cyclic_flats(full, rank):
    flats = [z for z in subsets(full)
             if all(rank[z ^ i] == rank[z] for i in bits(z))
             and all(rank[z | i] > rank[z] for i in bits(full ^ z))]
    lost = gained = 0
    for x, y in product(flats, repeat=2):
        meet = max((z for z in flats if not z & ~(x & y)), key=int.bit_count)
        join = min((z for z in flats if not (x | y) & ~z), key=int.bit_count)
        lost |= (x & y) ^ meet
        gained |= (x | y) ^ join
    return flats, lost, gained


def copy_ranks(labels, capacities, base):
    # Unnormalised rank. Every unit marginal must be zero or one,
    # and can only decrease upon adding any other occurrence.
    values = {}
    for x in product(*(range(a + 1) for a in capacities)):
        values[x] = min(b + sum(t for t, i in zip(x, labels) if not i & z)
                        for z, b in base.items())
        for j, t in enumerate(x):
            if not t:
                continue
            y = x[:j] + (t - 1,) + x[j+1:]
            diff = values[x] - values[y]
            assert diff in (0, 1)
            if diff:
                for k, s in enumerate(y):
                    if s:
                        less_x = x[:k] + (x[k] - 1,) + x[k+1:]
                        less_y = y[:k] + (s - 1,) + y[k+1:]
                        assert values[less_x] > values[less_y]
    return values


def check(rank, order_mode):
    full = len(rank) - 1
    flats, lost, gained = cyclic_flats(full, rank)
    fixed = lost & gained
    pilots = states = extensions = 0
    for live in subsets(full):
        if not live:
            continue
        labels = tuple(bits(live))
        for c in subsets(full ^ live):
            # The algorithm suppresses live loops and coloops first.
            if any(rank[c | i] == rank[c] or rank[(c | live) ^ i] < rank[c | live]
                   for i in labels):
                continue
            unit = {z: rank[z] - (z & c).bit_count() for z in flats}
            best = {}
            for x in subsets(live):
                costs = {z: u + (x & ~z).bit_count() for z, u in unit.items()}
                assert min(costs.values()) == rank[c | x] - c.bit_count()
                opts = [z for z in flats if costs[z] == min(costs.values())]
                best[x] = max(opts, key=int.bit_count)
                assert all(not z & ~best[x] for z in opts)
            low, high = best[0], best[live]
            assert not (live & low or live & ~high)
            assert all(not (low & ~z or z & ~high) for z in best.values())
            pinned = [z for z in flats if not (low & ~z or z & ~high)]
            # All labelled four-element matroids occur, so relabelling
            # realises every order using just the ascending order.
            orders = permutations(labels) if order_mode == 'all' else [labels]
            chains = []
            for order in orders:
                x = target = 0
                layers = []
                for i in order:
                    u, w = best[x], best[x | i]
                    assert not u & ~w
                    if rank[c | x | i] > rank[c | x]:
                        target |= i
                    if u != w:
                        layers.append((u, [z for z in pinned if not (u & ~z or z & ~w)]))
                    x |= i
                chains.append((order, target, layers))

            optional = live & ~(lost | gained)
            choices = subsets(optional) if order_mode == 'labelled' else [0]
            for extra, q in product(choices, (2, 3)):
                slots = (live & lost) | extra
                ranks = {}
                for sample in subsets(live & ~fixed):
                    a = tuple(1 if i & fixed else q if i & sample else 0 for i in labels)
                    base = {z: unit[z] + q * (z & slots & sample).bit_count()
                            - (z & slots & ~fixed).bit_count() for z in pinned}
                    values = copy_ranks(labels, a, base)
                    states += len(values)
                    ranks[sample] = values
                    for j, i in enumerate(labels):
                        if i & (fixed | sample):
                            continue
                        forced = ranks[sample | i]
                        t = q if i & slots else 0
                        for x, val in values.items():
                            assert forced[x[:j] + (t,) + x[j+1:]] == val + t
                            extensions += 1

                    for order, target, layers in chains:
                        h = {z: b - q * (z & target & sample).bit_count()
                             - (z & target & fixed).bit_count() for z, b in base.items()}
                        loss = sum(h[u] - min(h[z] for z in layer) for u, layer in layers)
                        x = [0] * len(labels)
                        prev = values[tuple(x)]
                        error = 0
                        for i in order:
                            j = labels.index(i)
                            x[j] = a[j]
                            cur = values[tuple(x)]
                            error += abs(cur - prev - a[j] * bool(i & target))
                            prev = cur
                        assert error <= 2 * loss + h[high] - h[low]
                        pilots += 1
    return pilots, states, extensions


def report(name, results):
    p, s, e = map(sum, zip(*results))
    print(name, p, 'pilot checks,', s, 'copy states,', e, 'extension identities')


if __name__ == '__main__':
    report('Four labels:', (check([max((b & z).bit_count() for b in bases)
                                   for z in range(16)], 'labelled') for bases in families(4)))
    # Diamond lattice, all labels oriented towards deletion.
    report('Three pairs:', [check([min(2, sum(bool(z & pair) for pair in (3, 12, 48)))
                                   for z in range(64)], 'all')])
    # Cycle matroid of K4 with one doubled edge. The other five edges
    # can each be both lost and gained, so their coefficients stay at one.
    edges = [3, 3, 5, 9, 6, 10, 12]

    def graphic_rank(z):
        parts = list(bits(15))
        for j, edge in enumerate(edges):
            if z >> j & 1:
                parts = [p for p in parts if not p & edge] + [sum(p for p in parts if p & edge)]
        return 4 - len(parts)

    table = list(map(graphic_rank, range(128)))
    _, lost, gained = cyclic_flats(127, table)
    assert lost & gained == 124
    report('Doubled edge:', [check(table, 'ascending')])
