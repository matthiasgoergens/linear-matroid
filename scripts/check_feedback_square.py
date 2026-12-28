"""Enumerate early coins, adaptive rate changes and late tickets with integer masses."""
from check_batch_repair import scan


def check(rank, orders, rows, policy="original"):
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
    num, den = (1, 3) if policy == "original" else (171, 616)
    if policy == "joint":
        num, den = 343, 1296
    flags = {a: frozenset(j for j in e if den*votes[a][j] > num*len(orders)*9**n)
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
                thin = policy == "thin"
                base = 20 if thin else 4 if policy == "promote" else 6
                eligible = a-group if thin else group-a
                if policy == "joint":
                    low, high = a-group, group-a
                    eligible = low | high
                for change in masks:
                    if not change <= eligible:
                        continue
                    s = (a-change) | t if thin else ref | change
                    hits = len(group & d[ref])
                    if policy == "joint":
                        s = ref.symmetric_difference(change) | t
                        signed = lambda z: len(z & group)-len(z-group)
                        assert signed(bits[s]) >= signed(bits[ref])
                        score = 147*n-343*len(group)+648*(2*hits-len(d[ref]))
                        chance = (15**len(change & low)*91**len(low-change)
                                  * 17**len(change & high)*154**len(high-change))
                    elif thin:
                        assert len(bits[s]-group) <= len(bits[ref]-group)
                        score = 9*(n-len(group))-40*(len(d[ref])-hits)
                        chance = 3**len(change) * 17**len(eligible-change)
                    else:
                        assert len(bits[s] & group) >= len(bits[ref] & group)
                        score = (120*hits-45*len(group) if base == 4 else
                                 90*hits-30*len(group))
                        chance = (base-1)**len(eligible-change)
                    mass = (3**(n-len(a)) * 8**(n-len(t)) *
                            chance * base**(n-len(eligible)))
                    if policy == "joint":
                        mass = (53**len(a)*171**(n-len(a)) * 8**(n-len(t))
                                * chance * 106**(n-len(low))*171**(n-len(high)))
                    kept = bits[s] | t
                    one, two = rows | kept, outside | kept
                    h = (bits[one] & rows) | (bits[two] & outside)
                    v = (d[one] & outside) | (d[two] & rows)
                    assert h <= bits[e] <= v
                    p = len(s)+len(d[s])+len(t-bits[s])
                    total += mass
                    saving += mass*(4*n-9*p-4*len(v)+36*len(h))
                    target += mass*score
                    count += 1
        if policy == "joint":
            assert total == (224*9*106*171)**n and 392*saving >= target
        else:
            assert total == (4*9*base)**n and 30*saving >= target
    return count


if __name__ == '__main__':
    orders = [(0,1,2,3), (3,0,2,1), (2,1,0,3)]
    for policy in ("original", "thin", "promote", "joint"):
        total = 0
        for rank in (lambda x: min(2,len(x)), lambda x: len({min(1,i) for i in x if i != 3})):
            for b in range(16):
                rows = frozenset(i for i in range(4) if b >> i & 1)
                total += check(rank, orders, rows, policy)
        print(policy, total, 'weighted cases passed')
