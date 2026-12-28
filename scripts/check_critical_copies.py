"""Integer-scaled fractional projections on small binary and Vamos instances."""
from random import Random

from check_batch_repair import vamos
from check_free_merge import binary
from check_packet_crossing import greedy
from check_packet_rows import subsets


def check(rank, order, inside, z, scale):
    ground = sum(order)
    outside = ground ^ inside
    winner = greedy(order, rank)
    sets = list(subsets(inside))
    prefix = [0]
    for x in order:
        if x & outside:
            prefix.append(prefix[-1] | x)

    def project(prices):
        cost = {s: sum(prices[x] for x in prices if x & s) for s in sets}
        f = [min(scale*rank(a | s) - cost[s] for s in sets) for a in prefix]
        gap = max(scale*(rank(ground)-rank(ground ^ s)) - cost[s] for s in sets)
        assert scale*rank(ground) - f[-1] == cost[inside] + gap
        inc = [b-a for a, b in zip(f, f[1:])]
        assert all(0 <= x <= scale for x in inc)
        return inc, gap

    low, gap = project(z)
    high, _ = project({x: min(scale, price+1) for x, price in z.items()})
    assert all(a >= b for a, b in zip(low, high))
    assert sum(low)-sum(high) <= sum(p < scale for p in z.values())

    paired = 0
    for x, y in zip(order, order[1:]):
        if x & winner & inside and y & inside and not y & winner:
            if rank((winner ^ x) | y) == rank(winner):
                paired |= x | y
    half, lack = project({x: scale//2 for x in z})
    h = (inside ^ paired).bit_count()
    truth = [scale*int(bool(winner & x)) for x in order if outside & x]
    assert sum(abs(a-b) for a, b in zip(half, truth)) <= scale*h//2
    assert lack <= scale*h//2
    return gap > 0, paired.bit_count()//2


if __name__ == '__main__':
    rng = Random(1584)
    labels = [1 << i for i in range(8)]
    table = [vamos({i for i in range(8) if s >> i & 1}) for s in range(256)]
    results = []
    for i in range(3000):
        rank = table if i % 2 else binary([rng.randrange(16) for _ in labels])
        rng.shuffle(labels)
        s = rng.randrange(256)
        results.append(check(rank.__getitem__, labels, s,
                             {x: rng.randrange(11) for x in labels if x & s}, 10))
    print('3000 projections, positive shortages and internal pairs:',
          tuple(map(sum, zip(*results))))
