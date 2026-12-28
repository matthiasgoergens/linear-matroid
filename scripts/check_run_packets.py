"""Check RUN_PACKETS with small caps to force spills. Sorting is an oracle here."""
from itertools import permutations
from random import Random


def chunks(packets, cap):
    size = sum(map(len, packets))
    if size <= cap:
        if packets:
            yield sum(packets, ())
        return
    prefix = 0
    for i, packet in enumerate(packets):
        prefix += len(packet)
        if 2 * prefix >= size:
            yield from chunks(packets[:i], cap)
            yield packet
            yield from chunks(packets[i+1:], cap)
            return


def check(order, fanouts, caps):
    rank = {x: i for i, x in enumerate(order)}
    gone = set()
    volume = 1
    current = {x: [(x,)] for x in order}
    spent = 0
    spills = 0
    for level, fanout in enumerate(fanouts):
        groups = {}
        for child, packets in current.items():
            parent = child // fanout
            groups.setdefault(parent, []).extend(packets)
            local = [x for x in order if x // (volume*fanout) == parent]
            owners = [x // volume for x in local]
            ends = [x for x, y in zip(owners, owners[1:]) if x == child and y != child]
            gaps = len(ends) - int(owners[-1] != child)
            cap = caps[level]
            before = len(gone)
            for packet in packets:
                assert len(packet) <= cap
                start = rank[packet[0]]
                assert packet[0] not in gone
                for x in packet:
                    if x not in gone and any(start < rank[z] < rank[x] and
                                             z // volume != child for z in local):
                        gone.add(x)
                        spills += 1
            spent += gaps * (cap-1)
            assert len(gone)-before <= gaps * (cap-1)
        volume *= fanout
        current = {}
        for parent, packets in groups.items():
            packets.sort(key=lambda p: rank[p[0]])
            new = list(chunks(packets, caps[level+1]))
            current[parent] = new
            assert len(new) <= 1 + 4*sum(map(len, new))/caps[level+1]
            live = [rank[x] for p in new for x in p if x not in gone]
            assert live == sorted(live)
            for i, p in enumerate(new):
                end = rank[new[i+1][0]] if i+1 < len(new) else len(order)
                assert all(rank[p[0]] <= rank[x] < end for x in p if x not in gone)
    assert len(gone) <= spent and len(current) == 1
    return spills


if __name__ == '__main__':
    for order in permutations(range(8)):
        check(order, [2,2,2], [1,2,3,8])
    rng = Random(3472)
    hits = 0
    for _ in range(2000):
        order = rng.sample(range(96), rng.randint(1,96))
        hits += check(order, [3,4,2,4], [1,3,6,10,96])
    print('40320 exhaustive orders, 2000 restrictions, spills:', hits)
