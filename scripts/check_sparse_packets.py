"""Check sample-packet forecast inheritance on every legal child order."""
from itertools import permutations
from check_drop_merge import bits, greedy, subsets
from check_signed_jumps import posets


def legal(order, down):
    seen = 0
    for x in order:
        seen |= x
        if down[x] & ~seen:
            return False
    return True


def check():
    keys = tuple(bits(15))
    cases = orders = cancelled = 0
    for down in posets(keys):
        for sample in subsets(15):
            for cap in (1, 2, 4):
                packets = []
                covered = 0
                for s in bits(sample):
                    new = tuple(bits(down[s] & ~covered))
                    for i in range(0, len(new), cap):
                        packets.append((s, new[i:i+cap]))
                    covered |= down[s]
                suffix = tuple(bits(15 ^ covered))
                # A public precedence between packets is forced by any
                # precedence of members, plus the within-sample tie order.
                edges = [(i, j) for i, (s, a) in enumerate(packets)
                         for j, (t, b) in enumerate(packets) if i != j and
                         ((s == t and i < j) or any(
                             x & down[y] for x in a for y in b))]
                assert all(i < j for i, j in edges)
                cases += 1
                for order in permutations(range(len(packets))):
                    if any(order.index(i) > order.index(j) for i, j in edges):
                        continue
                    blocks = [packets[i][1] for i in order]
                    lifted = sum(blocks, ()) + suffix
                    assert legal(lifted, down)
                    orders += 1
                    for weights in ((1, 2, 3, 4), (9, 9, 1, 1)):
                        w = dict(zip(keys, weights))
                        f = [min(6, sum(w[x] for x in bits(m))) for m in range(16)]
                        y = greedy(f, keys)
                        v = greedy(f, lifted)
                        before = sum(v[x] != y[x] for x in keys)
                        inside = sum(v[x] != y[x] for x in bits(covered))
                        after = sum(sum(v[x]-y[x] for x in block) != 0
                                    for block in blocks)
                        assert after <= inside <= before
                        cancelled += after < inside
    assert cancelled
    print(cases, orders, cancelled)


if __name__ == '__main__':
    check()
