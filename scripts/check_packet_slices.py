"""Audit the actual prefix slices, including packets with several charged dots."""
from functools import lru_cache
from itertools import permutations
from random import Random

from check_batch_repair import vamos
from check_free_merge import dim
from check_packet_crossing import greedy
from check_run_packets import chunks


def check(order, rank, schedule):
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
        history.append((size, cap, old, {x: a for a in packets for x in a}))
    proxy = sum(packets, ())
    q = {x: i for i, x in enumerate(proxy)}
    promotions = greedy(proxy, rank) & ~greedy(order, rank)
    claims = {}
    for y in proxy:
        if not promotions & y:
            continue
        # Scan P rows at the fixed Q column y until its marginal drops.
        base = sum(proxy[:q[y]])
        for x in order:
            if rank(base | x | y) == rank(base | x):
                break
            base |= x
        assert p[x] < p[y] and q[y] < q[x]
        for size, cap, old, groups in history:
            packet = groups[y]
            if p[packet[0]] <= p[x] < old[y]:
                break
        else:
            raise AssertionError('missing crossing')
        v = ((1 << size)-1) << (((y.bit_length()-1)//size)*size)
        assert not x & v and sum(packet) & ~v == 0
        claims.setdefault((v, cap), {}).setdefault(packet, []).append(x)
    largest = 0
    for (v, cap), groups in claims.items():
        end = 0
        for packet, rows in sorted(groups.items(), key=lambda item: p[item[0][0]]):
            assert len(set(rows)) == len(rows) < cap
            largest = max(largest, len(rows))
            j = q[packet[0]]
            assert proxy[j:j+len(packet)] == packet
            start = sum(order[:p[packet[0]]]) | sum(proxy[:j])
            assert end & ~start == 0
            end = sum(order[:1+max(p[x] for x in rows)]) | sum(proxy[:j+len(packet)])
            connectivity = rank(start | (end & v)) + rank(start | (end & ~v))
            connectivity -= rank(start) + rank(end)
            assert len(rows) <= connectivity
    return promotions.bit_count(), largest


if __name__ == '__main__':
    table = [vamos({i for i in range(8) if (1 << i) & s}) for s in range(256)]
    outcomes = [check(order, table.__getitem__, [(2, 2), (4, 4)])
                for order in permutations(1 << i for i in range(8))]
    rng = Random(131)
    for _ in range(1000):
        cols = [rng.randrange(1 << 17) for _ in range(48)]
        labels = rng.sample([1 << i for i in range(48)], rng.randint(18, 48))
        rank = lru_cache(None)(lambda s: dim(c for i, c in enumerate(cols) if s >> i & 1))
        outcomes.append(check(labels, rank, [(4, 3), (12, 7), (24, 12)]))
    print('40320 Vamos orders and 1000 binary restrictions, promotions:',
          sum(k for k, _ in outcomes), 'max charged to one packet:', max(w for _, w in outcomes))
