"""Check support propagation, local budgets and Hall against direct greedy."""
from itertools import permutations, product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, seq, rng):
    frozen = {x for x in seq if rng.randrange(7) == 0}
    free = [x for x in seq if x not in frozen]
    winners = scan(rank, frozen, free)
    shuffled = rng.sample(free, len(free))
    rows = scan(rank, frozen, shuffled)
    rows.update(x for x in free if rng.randrange(8) == 0)
    paid = {x for x in free if rng.randrange(5) == 0}
    support, prior = {}, {}
    for i, x in enumerate(free):
        d = {y for y in free[:i] if rng.randrange(2)}
        t = rows.copy()
        for y in rng.sample(sorted(t), len(t)):
            mask = frozen | d | (t - {y})
            if rank(mask | {x}) == rank(mask):
                t.remove(y)
        support[x], prior[x] = t, d

    # Test even subsets of winners whose supports use paid labels as predecessors.
    live = list(winners - paid)
    for bits in product(range(2), repeat=len(live)):
        union = set().union(*(support[x] for x, b in zip(live, bits) if b))
        assert sum(bits) <= rank(frozen | union) - rank(frozen)

    kept = set()

    def sweep(items, outside):
        def used(xs):
            return set().union(*(support[x] for x in xs))

        shared = used(items) & outside
        if len(items) <= 1:
            bag = used(items)
            msg = {x: prior[x] for x in items}
        else:
            cut = rng.randrange(1, len(items))
            a, b = items[:cut], items[cut:]
            left, u = sweep(a, outside | used(b))
            right, v = sweep(b, outside | used(a))
            bag, msg = u | v, {**left, **right}
        assert shared <= bag
        p, out, local = set(), {}, set()
        for x in sorted(msg, key=free.index):
            p.update(msg[x])
            assert p <= set(free[:free.index(x)])
            mask = frozen | p
            assert rank(mask | bag | {x}) == rank(mask | bag)
            if rank(mask | {x}) == rank(mask):
                assert x not in winners
            elif rank(mask | shared | {x}) > rank(mask | shared):
                local.add(x)
            else:
                out[x] = p.copy()
            p.add(x)
        assert len(local) <= rank(frozen | shared | bag) - rank(frozen | shared)
        assert len(out) <= rank(frozen | shared) - rank(frozen)
        kept.update(local)
        return out, shared

    assert sweep([x for x in shuffled if x not in paid], set()) == ({}, set())
    assert winners - paid <= kept and len(kept) <= len(rows)


if __name__ == '__main__':
    rng = Random(6213)
    for cols in product(range(4), repeat=4):
        rank = binary(cols)
        for order in permutations(range(4)):
            check(rank, order, rng)
    for _ in range(2000):
        check(vamos, rng.sample(range(8), 8), rng)
        check(binary([rng.randrange(64) for _ in range(12)]),
              rng.sample(range(12), 12), rng)
    print('10144 support sweeps passed')
