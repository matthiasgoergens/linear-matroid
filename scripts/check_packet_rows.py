"""Brute-force the row reassignment using only observed local capacities."""
from functools import lru_cache
from itertools import permutations
from random import Random

from check_batch_repair import vamos
from check_free_merge import dim
from check_packet_crossing import greedy
from check_run_packets import chunks


def subsets(universe):
    mask = universe
    while mask:
        yield mask
        mask = (mask - 1) & universe
    yield 0


def check(order, rank, schedule, audit=None):
    p = {x: i for i, x in enumerate(order)}
    packets = [(x,) for x in order]
    history = []
    for size, cap in schedule:
        bins = {}
        for a in packets:
            bins.setdefault((a[0].bit_length()-1)//size, []).append(a)
        old = {x: p[a[0]] for a in packets for x in a}
        packets = [a for group in bins.values() for a in chunks(group, cap)]
        packets.sort(key=lambda a: p[a[0]])
        history.append((size, old, {x: p[a[0]] for a in packets for x in a}))
    proxy = sum(packets, ())
    q = {x: i for i, x in enumerate(proxy)}
    g, f = greedy(order, rank), greedy(proxy, rank)
    rows, targets = g & ~f, f & ~g
    if targets.bit_count() < 2:
        return 0, 0, 0
    allowed, capacity = {}, {}
    collisions = 0
    for z in subsets(rows):
        forced = (g & f) | z
        remaining = greedy(proxy, lambda s: rank(s | forced)) & targets
        assert remaining.bit_count() == (rows ^ z).bit_count()
        loads = {}
        for y in proxy:
            if not remaining & y:
                continue
            for size, old, new in reversed(history):
                v = ((1 << size)-1) << (((y.bit_length()-1)//size)*size)
                keep = g | (targets & v)
                base = (sum(proxy[:q[y]]) & keep) | forced
                for x in order:
                    if not x & keep:
                        continue
                    if rank(base | x | y) == rank(base | x):
                        break
                    base |= x
                assert x & (rows ^ z) and new[y] <= p[x]
                if p[x] < old[y]:
                    assert not x & v and not loads.get(v, 0) & x
                    loads[v] = loads.get(v, 0) | x
                    break
            else:
                raise AssertionError('missing node')
        used = 0
        for v, r in loads.items():
            assert rank((g ^ r) | (targets & v)) == rank(g)
            capacity[v] = max(capacity.get(v, 0), r.bit_count())
            allowed[v] = allowed.get(v, 0) | r
            used |= r
        collisions += used.bit_count() < remaining.bit_count()
    # Exhaust all assignments, no access to an augmentation oracle.
    def combine(v):
        children = [w for w in allowed if w != v and w & v == w and
                    not any(w != u != v and w & u == w and u & v == u for u in allowed)]
        choices = {r for r in subsets(allowed.get(v, 0))
                   if r.bit_count() <= capacity.get(v, 0)
                   and rank((g ^ r) | (targets & v)) == rank(g)}
        for w in children:
            other = combine(w)
            choices = {a | b for a in choices for b in other if not a & b}
        return {r for r in choices if r.bit_count() <= (targets & v).bit_count()}
    assert rows in combine(sum(order)), (order, g, f, allowed, capacity, combine(sum(order)))
    if audit is not None:
        audit(g, f, allowed, capacity, proxy)
    return 1, 1 << rows.bit_count(), collisions


if __name__ == '__main__':
    table = [vamos({i for i in range(8) if (1 << i) & s}) for s in range(256)]
    results = [check(order, table.__getitem__, [(2, 2), (4, 4)])
               for order in permutations(1 << i for i in range(8))]
    rng = Random(541)
    for _ in range(3000):
        cols = [rng.randint(1, 255) for _ in range(16)]
        rank = lru_cache(None)(lambda s: dim(c for i, c in enumerate(cols) if s >> i & 1))
        order = [1 << i for i in range(16)]
        rng.shuffle(order)
        results.append(check(order, rank, [(2, 2), (4, 4), (8, 6)]))
    print('Inputs with at least two promotions, contractions, colliding loads:',
          tuple(map(sum, zip(*results))))
