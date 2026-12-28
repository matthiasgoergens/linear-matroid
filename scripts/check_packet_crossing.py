"""Compare the actual and proxy bases, auditing the complete triangle witness."""
from itertools import permutations
from random import Random

from check_batch_repair import vamos
from check_free_merge import dim
from check_run_packets import chunks


def greedy(order, rank):
    g = 0
    for y in order:
        if rank(g | y) > rank(g):
            g |= y
    return g


def check(order, rank, schedule):
    p = {x: i for i, x in enumerate(order)}
    g = greedy(order, rank)
    packets = [(x,) for x in order]
    stages = []
    for size, cap in schedule:
        def node(x):
            return (x.bit_length()-1)//size
        bins = {}
        for a in packets:
            assert all(node(x) == node(a[0]) for x in a)
            bins.setdefault(node(a[0]), []).append(a)
        old = {x: p[a[0]] for a in packets for x in a}
        packets = [a for group in bins.values() for a in chunks(group, cap)]
        packets.sort(key=lambda a: p[a[0]])
        new = {x: p[a[0]] for a in packets for x in a}
        stages.append((size, cap, old, new))
    proxy = sum(packets, ())
    q = {x: i for i, x in enumerate(proxy)}
    f = greedy(proxy, rank)
    claims = {}
    for y in proxy:
        if not (f & y) or g & y:
            continue
        def edge(x):
            return bool(g & x) and rank((g ^ x) | y) == rank(g)
        x = max((z for z in order if edge(z) and q[z] > q[y]), key=p.get)
        assert p[x] < p[y]
        hits = [(i, s) for i, s in enumerate(stages) if s[3][y] <= p[x] < s[2][y]]
        assert len(hits) == 1
        i, (size, cap, old, new) = hits[0]
        v = (y.bit_length()-1)//size
        assert v != (x.bit_length()-1)//size
        claims.setdefault((i, v), {}).setdefault(new[y], []).append((x, y))
    for (i, _), groups in claims.items():
        rows = []
        for k, pairs in sorted(groups.items()):
            assert len(pairs) < stages[i][1]
            x, y = pairs[0]
            for a, b in rows:
                assert p[a] < p[x] and q[b] < q[y]
                assert rank((g ^ x) | b) < rank(g)
            rows.append((x, y))
    return (f & ~g).bit_count(), max((len(v) for v in claims.values()), default=0)


if __name__ == '__main__':
    rng = Random(12237)
    table = [vamos({i for i in range(8) if (1 << i) & s}) for s in range(256)]
    outcomes = [check(order, table.__getitem__, [(2, 2), (4, 4)])
                for order in permutations(1 << i for i in range(8))]
    def r(mask):
        return dim(c for j, c in enumerate(cols) if mask >> j & 1)

    for _ in range(1000):
        n = 64
        labels = rng.sample([1 << i for i in range(n)], rng.randint(16, n))
        cols = [rng.randrange(1 << 20) for _ in range(n)]
        outcomes.append(check(labels, r, [(4, 2), (16, 5), (32, 11)]))
    # Two disjoint parallel pairs. Each outside winner falls between
    # the two labels of a different packet at the same node.
    cols = [1, 2, 4, 8, 16, 2, 0, 0, 0, 0, 16]
    double = check([1, 32, 2, 4, 8, 1024, 16], r, [(5, 2)])
    assert double == (2, 2)
    print('Two-packet witness:', double)
    print('40320 Vamos orders and 1000 binary restrictions, promotions:',
          sum(k for k, _ in outcomes), 'longest triangle:', max(w for _, w in outcomes))
