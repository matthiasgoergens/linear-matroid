"""Enumerate early coins, adaptive promotions and late tickets with integer masses."""
from check_batch_repair import scan


def check(rank, orders, rows):
    n = len(orders[0])
    e = frozenset(range(n))
    masks = [frozenset(j for j in e if b >> j & 1) for b in range(1 << n)]
    outside = e - rows
    def run(order):
        def surprise(s):
            return (rows & s) ^ scan(rank, rows-s, [x for x in order if x in s])
        bits = {s: surprise(s) for s in masks}
        potential = {s: frozenset(x for x in e if x in bits[s | {x}]) for s in masks}
        return bits, potential

    cases = [run(order) for order in orders]
    votes = {a: [sum(8**(n-len(t)) for _,d in cases for t in masks
                    if j in d[a | t]) for j in e] for a in masks}
    flags = {a: frozenset(j for j in e if 3*votes[a][j] > len(orders)*9**n)
             for a in masks}
    for a in masks:
        for j in e-a:
            side = rows if j in rows else outside
            old, new = flags[a], flags[a | {j}]
            assert (j in old) == (j in new)
            assert new & side <= old and old-side <= new
    count = 0
    for bits, d in cases:
        total = saving = target = 0
        for a in masks:
            group = flags[a]
            for t in masks:
                ref = a | t
                for add in masks:
                    if not add <= group-a:
                        continue
                    s = ref | add
                    mass = (3**(n-len(a)) * 8**(n-len(t)) *
                            5**len(group-a-add) * 6**(n-len(group-a)))
                    assert len(bits[s] & group) >= len(bits[ref] & group)
                    kept = bits[s] | t
                    one, two = rows | kept, outside | kept
                    h = (bits[one] & rows) | (bits[two] & outside)
                    v = (d[one] & outside) | (d[two] & rows)
                    assert h <= bits[e] <= v
                    p = len(s)+len(d[s])+len(t-bits[s])
                    total += mass
                    saving += mass*(4*n-9*p-4*len(v)+36*len(h))
                    target += mass*(3*len(group & d[ref])-len(group))
                    count += 1
        assert total == (4*9*6)**n and saving >= target
    return count


if __name__ == '__main__':
    orders = [(0,1,2,3), (3,0,2,1), (2,1,0,3)]
    total = 0
    for rank in (lambda x: min(2,len(x)), lambda x: len({min(1,i) for i in x if i != 3})):
        for b in range(16):
            rows = frozenset(i for i in range(4) if b >> i & 1)
            total += check(rank, orders, rows)
    print(total, 'weighted cases passed')
