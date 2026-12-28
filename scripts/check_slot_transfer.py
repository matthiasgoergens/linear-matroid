"""Check every true prefix, with all choices of sorted subset in small fixtures."""
from functools import lru_cache


def check_slots(pred, rank, members, orders, switches):
    full = len(rank) - 1
    succ = {x: sum(y for y in members[full] if pred[y] & x) for x in members[full]}

    def greedy(u, seq):
        won = 0
        for x in seq:
            if rank[u | x] > rank[u]:
                won |= x
            u |= x
        return won

    @lru_cache(None)
    def public(c, chain):
        out = full ^ c
        layers = []
        u = out
        while u:
            layer = sum(x for x in members[u] if not pred[x] & u)
            layers.append(layer)
            u ^= layer
        priority = [x for layer in layers for x in members[layer]]
        height = len(layers)
        size = max(t.bit_count() for t in switches if not t & c)
        lo, hi = {}, {}
        for x in members[out]:
            lo[x] = max([0]+[i+1 for i, y in enumerate(chain) if y & pred[x]])
            hi[x] = min([len(chain)]+[i for i, y in enumerate(chain) if y & succ[x]])
        slots = []
        for t in range(len(chain)+1):
            f = sum(chain[:t])+sum(x for x in priority if hi[x] < t)
            a = sum(x for x in priority if lo[x] <= t <= hi[x])
            w = greedy(f, [x for x in priority if x & a])
            slots.append((f, a, w))
        tests = {}
        for x in priority:
            bits = [bool(slots[t][2] & x) for t in range(lo[x], hi[x]+1)]
            assert bits and bits == sorted(bits, reverse=True)
            tests[x] = lo[x]+sum(bits)
        return out, lo, hi, slots, tests, height*size

    @lru_cache(None)
    def reference(c, chain, early):
        out, lo, hi, slots, _, _ = public(c, chain)
        seq = []
        for t in range(len(slots)):
            seq.extend(x for x in members[early] if lo[x] == t)
            seq.extend(x for x in members[out ^ early] if hi[x] == t)
            if t < len(chain):
                seq.append(chain[t])
        return greedy(0, seq)

    count = 0
    for order, before, _ in orders:
        for c in range(full+1):
            chain = tuple(x for x in order if c & x)
            out, lo, hi, slots, tests, budget = public(c, chain)
            early = 0
            for x in members[out]:
                k = tests[x]
                if k > hi[x] or (k > lo[x] and before[chain[k-1]] & x):
                    early |= x
            basis = reference(c, chain, early)
            t = u = 0
            for x in order:
                u |= x
                t += bool(x & c)
                f, a, w = slots[t]
                assert f & u == f and u & ~(f | a) == 0
                local = rank[u] - rank[f] - (w & u).bit_count()
                assert rank[u] - (basis & u).bit_count() <= local <= budget
            count += 1
    public.cache_clear()
    reference.cache_clear()
    return count


if __name__ == '__main__':
    import check_swing
    check_swing.main()
