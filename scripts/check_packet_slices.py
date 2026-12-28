"""Audit the actual prefix slices, including packets with several charged dots."""
from functools import lru_cache
from itertools import permutations
from random import Random

from check_batch_repair import vamos
from check_free_merge import dim
from check_packet_crossing import greedy
from check_run_packets import chunks


def check(order, rank, schedule, local=False):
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
    g = greedy(order, rank)
    promotions = greedy(proxy, rank) & ~g
    changes = 0
    if local:
        promotions &= local
    claims = {}
    for y in proxy:
        if not promotions & y:
            continue
        previous = len(order)
        found = False
        for size, cap, old, groups in history:
            v = ((1 << size)-1) << (((y.bit_length()-1)//size)*size)
            keep = g | (promotions & v) if local else sum(order)
            base = sum(proxy[:q[y]]) & keep
            for x in order:
                if not x & keep:
                    continue
                if rank(base | x | y) == rank(base | x):
                    break
                base |= x
            assert p[x] < p[y] and q[y] < q[x] and p[x] <= previous
            changes += int(p[x] < previous < len(order))
            previous = p[x]
            packet = groups[y]
            if not found and p[packet[0]] <= p[x] < old[y]:
                found = True
                assert not x & v and sum(packet) & ~v == 0
                claims.setdefault((v, cap, keep), {}).setdefault(packet, []).append(x)
        assert found
    largest = 0
    for (v, cap, keep), groups in claims.items():
        end = 0
        for packet, rows in sorted(groups.items(), key=lambda item: p[item[0][0]]):
            assert len(set(rows)) == len(rows) < cap
            largest = max(largest, len(rows))
            j = q[packet[0]]
            assert proxy[j:j+len(packet)] == packet
            start = sum(order[:p[packet[0]]]) | sum(proxy[:j])
            start &= keep
            assert end & ~start == 0
            end = sum(order[:1+max(p[x] for x in rows)]) | sum(proxy[:j+len(packet)])
            end &= keep
            connectivity = rank(start | (end & v)) + rank(start | (end & ~v))
            connectivity -= rank(start) + rank(end)
            assert len(rows) <= connectivity
    return promotions.bit_count(), largest, changes


if __name__ == '__main__':
    table = [vamos({i for i in range(8) if (1 << i) & s}) for s in range(256)]
    outcomes = [check(order, table.__getitem__, [(2, 2), (4, 4)])
                for order in permutations(1 << i for i in range(8))]
    local = [check(order, table.__getitem__, [(2, 2), (4, 4)], 255)
             for order in permutations(1 << i for i in range(8))]
    rng = Random(131)
    for _ in range(1000):
        cols = [rng.randrange(1 << 17) for _ in range(48)]
        labels = rng.sample([1 << i for i in range(48)], rng.randint(18, 48))
        rank = lru_cache(None)(lambda s: dim(c for i, c in enumerate(cols) if s >> i & 1))
        outcomes.append(check(labels, rank, [(4, 3), (12, 7), (24, 12)]))
        local.append(check(labels, rank, [(4, 3), (12, 7), (24, 12)],
                           (1 << 48)-1 if _ % 2 else 0xaaaaaaaaaaaa))
    print('Local promotions:', sum(k for k, _, _ in local),
          'row changes:', sum(c for _, _, c in local))
    print('40320 Vamos orders and 1000 binary restrictions, promotions:',
          sum(k for k, _, _ in outcomes), 'max charged to one packet:', max(w for _, w, _ in outcomes))
