"""Exhaust all samples of both the visible items and the hidden terms."""
from random import Random
from check_scaled_pilot import oracle, route


def networks(rng):
    count = 0
    for _ in range(100):
        h = rng.randint(2, 4)
        starts = [rng.randint(1, h) for _ in range(rng.randint(2, 5))]
        arcs = [(i, j) for i in range(1, h+1) for j in range(h+1)
                if i != j and rng.random() < .45]
        caps = [rng.choice([None, 1, 1, 2]) for _ in arcs]
        if sum(c or 0 for c in caps) > 7:
            continue
        full = (1 << len(starts))-1
        G = oracle(starts, arcs, caps)(full)
        users = route(starts, arcs, caps, G)
        # Allocate public coin positions per unit. Match units to paths
        # solely for computing the witness, never for the sampled oracle.
        events = []
        offset = 0
        for j, cap in enumerate(caps):
            if cap is not None:
                for i in range(len(starts)):
                    if users[j] >> i & 1:
                        events.append((i, j, offset))
                        offset += 1
                offset += cap - users[j].bit_count()
        steps = []
        for i, start in enumerate(starts):
            if G >> i & 1:
                v, prev = start, offset+i
                while v:
                    j = next(j for j, (u, _) in enumerate(arcs)
                             if u == v and users[j] >> i & 1)
                    if caps[j] is not None:
                        pos = next(k for x, y, k in events if x == i and y == j)
                        steps.append((v, prev, pos))
                        prev = pos
                    v = arcs[j][1]
        for hidden in range(1 << offset):
            a = 0
            sampled = []
            for c in caps:
                sampled.append(None if c is None else
                               ((hidden >> a) & ((1 << c)-1)).bit_count())
                a += c or 0
            pred = oracle(starts, arcs, sampled)
            for S in range(full+1):
                coins = hidden | (S << offset)
                w = [0]*(h+1)
                for v, old, new in steps:
                    w[v] += ((coins >> new) & 1) - ((coins >> old) & 1)
                err = ((pred(S) ^ G) & S).bit_count()
                assert err <= sum(map(abs, w))
                count += 1
    return count


def resources(rng):
    # Realise hidden ranks by distinct uniform matroids on arbitrary
    # subsets of the resource types. Check via independent matching.
    count = 0
    for _ in range(50):
        h = 3
        n = 5
        labels = [rng.randrange(1, 1 << h) for _ in range(n)]
        terms = [(rng.randrange(1, 1 << h), rng.randint(1, 2)) for _ in range(3)]
        def solve(S, J):
            table = [sum(min(k, (mask & z).bit_count()) for j, (mask, k)
                         in enumerate(terms) if J >> j & 1) for z in range(1 << h)]
            G = 0
            for i, elig in enumerate(labels):
                if S >> i & 1:
                    before = min(table)
                    table = [v + bool(elig & ~z) for z, v in enumerate(table)]
                    if min(table) > before:
                        G |= 1 << i
            return G

        G = solve(31, 7)
        def assign(i, used):
            if i == n:
                return []
            if not G >> i & 1:
                return assign(i+1, used)
            for j, (mask, k) in enumerate(terms):
                if used[j].bit_count() >= k:
                    continue
                for x in range(h):
                    bit = 1 << x
                    if bit & mask & labels[i] & ~used[j]:
                        nxt = used.copy()
                        nxt[j] |= bit
                        tail = assign(i+1, nxt)
                        if tail is not None:
                            return [(i,j,x)] + tail
        matching = assign(0, [0]*len(terms))
        assert matching is not None
        for S in range(32):
            for J in range(8):
                w = [0]*h
                for i,j,x in matching:
                    w[x] += ((J >> j) & 1) - ((S >> i) & 1)
                assert (solve(S,J) ^ (G&S)).bit_count() <= sum(map(abs,w))
                count += 1
    return count


if __name__ == '__main__':
    rng = Random(4807)
    print(networks(rng), 'network samples and', resources(rng), 'resource samples passed')
