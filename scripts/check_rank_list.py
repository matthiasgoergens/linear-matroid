"""Enumerate two-stage rank bills with row coins and outsider-key coins.

Each rank table is indexed by occurrence masks. A key is itself a mask
of occurrences, with ties broken by increasing bit index. Integer masses
give exact probabilities for row rate 3/4 and outsider-key rate 1/4.
"""
from itertools import combinations, permutations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def small_matroids(n):
    for r in range(n + 1):
        candidates = [sum(c) for c in combinations(bits((1 << n) - 1), r)]
        for family in range(1, 1 << len(candidates)):
            bases = [b for i, b in enumerate(candidates) if family >> i & 1]
            rank = [max((x & b).bit_count() for b in bases) for x in range(1 << n)]
            if all(rank[x] + rank[y] >= rank[x & y] + rank[x | y]
                   for x in range(1 << n) for y in range(1 << n)):
                yield rank


def orders(mask):
    """All ordered partitions, including all tie patterns."""
    if not mask:
        yield ()
    for first in subsets(mask):
        if first:
            for tail in orders(mask ^ first):
                yield (first,) + tail


def check(rank, keys):
    ground = len(rank) - 1
    r = rank[ground]
    order = [e for key in keys for e in bits(key)]

    def greedy(active, forced=0):
        chosen = forced
        for e in order:
            if e & active and rank[chosen | e] > rank[chosen]:
                chosen |= e
        return chosen ^ forced

    optimum = greedy(ground)
    draws = 0
    # Choose the list after seeing the sampled restriction. Check every
    # possible basis extension, even if the list rule uses the true order.
    kept = sampled_rank = 0
    for t in range(1 << len(keys)):
        wt = 3 ** (len(keys) - t.bit_count())
        a = sum(x for i, x in enumerate(keys) if t >> i & 1)
        w = greedy(a)
        retained = sum(greedy(w | x) & x for x in keys)
        assert greedy(retained) == optimum
        kept += wt * retained.bit_count()
        sampled_rank += wt * rank[a]
        for rows in subsets(a):
            if rows.bit_count() != rank[a] or rank[rows] != rank[a]:
                continue
            cost = 0
            for frozen in subsets(rows):
                draws += 1
                free = greedy(a ^ frozen, frozen)
                z = 0
                for i in bits(frozen):
                    base = (frozen ^ i) | free
                    new = next(e for e in order if e & a and rank[base | e] == rank[a])
                    assert free | new == greedy(a ^ (frozen ^ i), frozen ^ i)
                    if new == i:
                        z |= i
                fixed = free | z
                assert fixed | greedy(a ^ fixed, fixed) == w
                cost += 3 ** (rank[a] - frozen.bit_count()) * (rank[a] - z.bit_count())
            assert 16 * cost <= (13 * rank[a] + 4 * (w & ~rows).bit_count()) * 4**rank[a]
    assert kept == 4 * sampled_rank
    for rows in subsets(ground):
        if rows.bit_count() != r or rank[rows] != r:
            continue
        errors = (optimum & ~rows).bit_count()
        outsiders = [key & ~rows for key in keys if key & ~rows]
        k = len(outsiders)
        bill = retained = 0
        for t in range(1 << k):
            wt = 3 ** (k - t.bit_count())
            pool = sum(x for i, x in enumerate(outsiders) if t >> i & 1)
            active = rows | pool
            w = greedy(active)

            # The old winners span every old prefix. Add one whole key
            # at a time, recovering even the individual outsider winners.
            survivors = 0
            for x in outsiders:
                hits = greedy(w | x) & x
                assert hits == greedy(active | x) & x
                survivors |= hits
            assert not (optimum & ~(rows | survivors))
            assert greedy(rows | survivors) == optimum
            retained += wt * survivors.bit_count()

            pilots = {s: greedy(s | pool, rows ^ s) for s in subsets(rows)}
            sum_v = sum_j = 0
            for s, u in pilots.items():
                draws += 1
                ws = 3 ** s.bit_count()
                assert u.bit_count() == s.bit_count()
                fixed_rows = sum(i for i in bits(rows) if pilots[s | i] & i)
                fixed_out = u & pool
                fixed = fixed_rows | fixed_out
                assert not (fixed & ~w)
                v = (rows ^ fixed_rows).bit_count()
                j = fixed_out.bit_count()
                assert j <= errors
                assert rank[active] - rank[fixed] == v - j
                assert fixed | greedy(active ^ fixed, fixed) == w
                sum_v += ws * v
                sum_j += ws * j
                bill += wt * ws * (s.bit_count() + v - j)
            assert 3 * sum_v == 4 * sum_j
        # E[retained outsiders] <= 4 errors, E[rank bill] <= 3r/4 + errors/3.
        assert retained <= 4 * errors * 4**k
        assert 12 * bill <= (9 * r + 4 * errors) * 4**(r + k)
    return draws


def main():
    count = draws = 0
    for n in range(1, 5):
        for rank in small_matroids(n):
            count += 1
            draws += sum(check(rank, keys) for keys in orders((1 << n) - 1))
    print(count, 'labelled matroids through four occurrences,', draws, 'draws')

    # Graphic K4 with three edges sharing one key and two sharing another.
    edges = list(combinations(range(4), 2))
    rank = []
    for mask in range(64):
        component = list(range(4))
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                component = [component[x] if c == component[y] else c for c in component]
        rank.append(4 - len(set(component)))
    draws = sum(check(rank, keys) for keys in permutations((0b010101, 0b001010, 0b100000)))
    print('K4 with repeated keys,', draws, 'draws')


if __name__ == '__main__':
    main()
