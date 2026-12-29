"""Compare compressed jump thresholds with direct augmented greedy counts.

Use a hidden coverage cost and a private cap per block. Occurrence rank
is the minimum over hidden states of the cost plus the live contributions
capped at q times the block cap. Each label has q interchangeable copies.
"""
from random import Random


def run(rng):
    h, q = rng.randrange(1, 5), rng.randrange(1, 9)
    blocks = range(rng.randrange(2, 8))
    sizes = [rng.randrange(1, 5) for _ in blocks]
    cap = [q*rng.randint(1, n) for n in sizes]
    types = [rng.randrange(1, 1 << h) for _ in blocks]
    cover = [(rng.randrange(1, 1 << h), rng.randrange(1, 3*q+1))
             for _ in range(2*h)]
    table = [(sum(c for t, c in cover if z & t),
              [i for i in blocks if types[i] & ~z]) for z in range(1 << h)]

    def rank(counts):
        return min(c+sum(min(cap[i], counts[i]) for i in active)
                   for c, active in table)

    order = [i for i in blocks for _ in range(sizes[i])]
    rng.shuffle(order)
    selected = {i for i in blocks if rng.randrange(2) == 0}
    counts = [0]*len(blocks)
    winners = []
    for j, i in enumerate(order):
        if i in selected:
            before = rank(counts)
            counts[i] += q
            winners.append((j, i, rank(counts)-before))

    probes = skips = 0
    for t, b in enumerate(order):
        if b in selected:
            continue
        full = [0]*len(blocks)
        for i in order[:t]:
            if i in selected or i == b:
                full[i] += q
        before = rank(full)
        full[b] += q
        true = 2*(rank(full)-before) >= q

        pool = [0]*len(blocks)
        for _, i, k in winners:
            pool[i] += k
        pool[b] = q*order[:t].count(b)+(q+1)//2

        def larger(p):
            return rank(p) - sum(p) + p[b]

        def bit(p):
            prior = p.copy()
            prior[b] -= 1
            return rank(p) > rank(prior)

        short = pool.copy()
        predicted = bit(short)
        boundary = None
        for j, i, k in reversed(winners):
            old = larger(pool)
            pool[i] -= k
            assert larger(pool) >= old
            if larger(pool) > old:
                short[i] -= k
                if not predicted and boundary is None and bit(short):
                    boundary = j
            else:
                skips += 1
            assert larger(short) == larger(pool) and bit(short) == bit(pool)
        if boundary is not None:
            predicted = t < boundary
            probes += 1
        assert predicted == true
    return sum(i not in selected for i in order), probes, skips


if __name__ == '__main__':
    rng = Random(9527)
    totals = [sum(column) for column in zip(*(run(rng) for _ in range(1000)))]
    print('external queries, nonconstant probes, skipped jumps:', totals)
