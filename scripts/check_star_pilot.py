"""Cyclic-flat pilot with one shared correction on the stars of K_m."""
from itertools import combinations, combinations_with_replacement

from check_lattice_pilot import bits, cyclic_flats, subsets


def check_marginals(labels, base, q):
    # Lists of sorted one-bit labels represent occurrence multisets.
    # The full-set cut caps rank at q+2. At size >= q+2 the only
    # smaller possible rank is q+1, attained exactly on a star. Its
    # identity is unique (no label has more than q copies). Thus beyond
    # this size a marginal only drops, from one on leaving a star to
    # zero after leaving. Test every step up through size q+3.
    values = {(): 0}
    for size in range(1, q + 4):
        for x in combinations_with_replacement(labels, size):
            if any(x[j] == x[j+q] for j in range(size - q)):
                continue
            value = min(b + sum(not (i & z) for i in x) for z, b in base.items())
            values[x] = value
            for j in range(size):
                y = x[:j] + x[j+1:]
                diff = value - values[y]
                assert diff in (0, 1)
                if diff:
                    for k in range(len(y)):
                        t = k + (k >= j)
                        assert values[x[:t] + x[t+1:]] > values[y[:k] + y[k+1:]]
    return len(values)


def check(m):
    edges = list(combinations(range(m), 2))
    full = (1 << len(edges)) - 1
    labels = tuple(bits(full))
    stars = [sum(i for i, e in zip(labels, edges) if v in e) for v in range(m)]
    unit = {0: 0, full: 3, **{star: 2 for star in stars}}
    rank = [min(b + (x & ~z).bit_count() for z, b in unit.items())
            for x in range(full + 1)]
    flats, lost, gained = cyclic_flats(full, rank)
    assert set(flats) == set(unit) and lost == gained == full

    # Lexicographic order starts with the whole first star. The other
    # order starts with a matching and skips all intermediate optima.
    pair = (labels[0], labels[edges.index((2, 3))])
    witness = sum(labels[edges.index(e)] for e in [(0, 3), (1, 4)])
    orders = [labels, pair + tuple(i for i in labels if i not in pair)]
    for q in (2, 3):
        base = {z: b + (q-1) * bool(z) for z, b in unit.items()}
        states = check_marginals(labels, base, q)
        sampled = [min(b + q * (x & ~z).bit_count() for z, b in base.items())
                   for x in range(full + 1)]
        assert sampled[0] == 0
        tight = pilots = 0
        for order in orders:
            prefix = target = u = 0
            layers = []
            for i in order:
                if rank[prefix | i] > rank[prefix]:
                    target |= i
                prefix |= i
                w = max((z for z in flats if unit[z] + (prefix & ~z).bit_count()
                         == rank[prefix]), key=int.bit_count)
                assert not u & ~w
                if u != w:
                    layers.append((u, [z for z in flats if not u & ~z and not z & ~w]))
                u = w
            assert u == full
            for sample in subsets(full):
                h = {z: b - q * (z & target & sample).bit_count() for z, b in unit.items()}
                loss = sum(h[t] - min(h[z] for z in layer) for t, layer in layers)
                x = error = 0
                for i in order:
                    if sample & i:
                        error += abs(sampled[x | i] - sampled[x] - q * bool(target & i))
                        x |= i
                extra = error - (2 * loss + h[full] - h[0])
                assert extra <= q - 1
                tight += extra == q - 1
                pilots += 1
                # The disjoint losers 03 and 14 reach the enlarged rank
                # without sampling a winner, attaining the additive term.
                if order == labels and sample == witness:
                    assert not sample & target and extra == q - 1
        print('K', m, 'q', q, states, 'copy states,', pilots, 'pilots,', tight, 'tight')


if __name__ == '__main__':
    for size in (5, 6):
        check(size)
