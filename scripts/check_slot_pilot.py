"""Two-sided pilot on every 2 by 2 graph, minor, order and sample."""
from itertools import permutations, product
from check_layer_walk import subsets, bits


def check(neighbours, fixed, order):
    jobs, slots = 3, 12
    live = sum(order)
    deleted = 15 ^ (fixed | live)

    def need(x):
        return (neighbours[0] if x & 1 else 0) | (neighbours[1] if x & 2 else 0)

    def canonical(z):
        v = need(z)
        return v | sum(j for j in (1, 2) if need(j) & ~v == 0)

    closed = [z for z in range(16) if not need(z) & ~z]
    all_cuts = [z for z in closed if canonical(z) == z]

    def cost(x, z, sample, q):
        constant = (z & deleted & slots).bit_count() - (z & fixed & jobs).bit_count()
        return constant + q * ((x & ~z & sample).bit_count() +
                               (z & slots & sample).bit_count())

    def best(x, cuts):
        # Greatest original optimizer, then canonicalize it.
        z = min(cuts, key=lambda t: (cost(x, t, live, 1), -t.bit_count()))
        return canonical(z)

    low, high = best(0, closed), best(live, closed)
    cuts = [z for z in closed if low & ~z == 0 and z & ~high == 0]
    chain = [low]
    prefixes = [0]
    for i in order:
        prefixes.append(prefixes[-1] | i)
        chain.append(best(prefixes[-1], closed))
        assert not chain[-2] & ~chain[-1]
    ranks = [cost(x, z, live, 1) for x, z in zip(prefixes, chain)]
    target = sum(i for i, a, b in zip(order, ranks, ranks[1:]) if b > a)
    # Pinning can make some terms constant. Check the no-loop,
    # no-coloop case used by the algorithm.
    if low & live or live & ~high:
        return 0

    def run(s, q, x):
        return min(cost(x, z, s, q) for z in cuts)

    count = 0
    for q, s in product((2, 3), subsets(live)):
        def h(z):
            return cost(target, z, s, q) - q * (target & s).bit_count()
        loss = 0
        for a, b in zip(chain, chain[1:]):
            layer = [z for z in cuts if not a & ~z and not z & ~b]
            best_value = min(map(h, layer))
            assert best_value == min(h(z) for z in layer if z in all_cuts)
            loss += h(a) - best_value
        sampled = [run(s, q, x) for x in prefixes]
        error = sum(abs(b - a - q * bool(i & target & s))
                    for i, a, b in zip(order, sampled, sampled[1:]))
        assert error <= 2 * loss + h(high) - h(low)
        for i in bits(live & ~s):
            for x in subsets(s):
                forced = x | (i & slots)
                assert run(s | i, q, forced) == run(s, q, x) + q * bool(i & slots)
        count += 1
    return count


if __name__ == '__main__':
    total = 0
    for graph in product(range(0, 16, 4), repeat=2):
        for live in subsets(15):
            for fixed in subsets(15 ^ live):
                for order in permutations(bits(live)):
                    total += check(graph, fixed, order)
    print(total, 'pilot checks')
