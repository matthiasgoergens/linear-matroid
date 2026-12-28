"""Check recursive cyclic-flat splits with a rank oracle.

Run python3 scripts/check_cyclic_split.py. Orders simulate both greedy algorithms.
This checks correctness and split depth, without measuring comparison costs.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from check_batch_repair import vamos
from check_boundary import greedy


def subsets(e):
    for i in range(len(e)+1):
        for s in combinations(sorted(e), i):
            yield frozenset(s)


def height(missing):
    h = {}
    for x in sorted(missing, key=len):
        h[x] = 1 + max((v for y, v in h.items() if y < x), default=0)
    return max(h.values(), default=0)


def instance(n, oracle):
    ground = frozenset(range(n))
    table = {x: oracle(x) for x in subsets(ground)}

    @lru_cache(None)
    def minor(e, fixed):
        def r(x):
            return table[fixed | x] - table[fixed]

        cyclic = {x for x in subsets(e)
                  if all(r(x | {a}) > r(x) for a in e-x)
                  and all(r(x - {a}) == r(x) for a in x)}
        return r, cyclic

    def solve(order, e, fixed, quotas):
        r, cyclic = minor(e, fixed)
        quotas = quotas | {e}
        missing = cyclic - quotas
        bound = height(missing)
        g, h = set(), set()
        prefix = None
        for a in order:
            if a not in e:
                continue
            if r(g | {a}) > len(g):
                g.add(a)
            if all(len(h & x) < r(x) for x in quotas if a in x):
                h.add(a)
                if prefix is None and r(h) < len(h):
                    prefix = h.copy()
                    pivot = a
        assert len(g) == len(h) == r(e)
        violated = {x for x in cyclic if len(h & x) > r(x)}
        if bound <= 1:
            assert len(violated) <= 1
        if prefix is None:
            assert not violated and h == g
            return h, 0

        circuit = {a for a in prefix if r(prefix-{a}) == len(prefix)-1}
        assert r(circuit) == len(circuit)-1
        assert all(r(circuit-{a}) == len(circuit)-1 for a in circuit)
        f = frozenset(a for a in e if r(circuit | {a}) == r(circuit))
        assert f and f < e and f in missing and f in violated
        assert pivot in circuit and g & f == circuit - {pivot}
        assert prefix - {pivot} <= g

        left = {x for x in quotas if x <= f} | {f}
        right = {x-f for x in quotas if f <= x} | {frozenset()}
        _, lc = minor(f, fixed)
        _, rc = minor(e-f, fixed | f)
        assert lc <= cyclic and {x | f for x in rc} <= cyclic
        assert lc-left <= {x for x in missing if x < f}
        assert {x | f for x in rc-right} <= {x for x in missing if f < x}
        a = circuit - {pivot}
        # Independently solve the restriction as a cross-check.
        assert solve(order, f, fixed, left)[0] == a
        b, v = solve(order, e-f, fixed | f, right)
        depth = 1 + v
        assert a | b == g and depth <= bound
        return a | b, depth

    empty = frozenset()
    _, cyclic = minor(ground, empty)

    def median(order, quotas):
        # Compute global witnesses independently of the algorithm.
        def core(p):
            flat = frozenset(a for a in ground if table[p | {a}] == table[p])
            return frozenset(a for a in flat if table[flat - {a}] == table[flat])

        witnesses = set()
        for j in range(1, len(order)+1):
            p = frozenset(order[:j])
            d = core(p)
            if d and d not in quotas:
                assert d in cyclic and all(z <= d for z in witnesses)
                witnesses.add(d)

        def visit(k, items):
            active = [a for a in items if table[k | {a}] > table[k]]
            # Use an arbitrary basis, independent of the order of k.
            base = set()
            for a in sorted(k):
                if table[frozenset(base | {a})] > len(base):
                    base.add(a)
            h = set()
            witness = None
            cap = table[k | frozenset(active)] - table[k]
            for a in active:
                if len(h) == cap:
                    break
                if all(len((base | h) & x) < table[x] for x in quotas if a in x):
                    h.add(a)
                    if witness is None and table[k | h] < table[k] + len(h):
                        p = frozenset(order[:order.index(a)+1])
                        witness = core(p)
                        assert witness in witnesses and a in witness
            assert len(h) == cap
            if witness is None:
                return h, set(), 0
            mid = len(active)//2
            assert mid > 0
            cut = items.index(active[mid])
            l, u, s = visit(k, items[:cut])
            r, v, t = visit(k | frozenset(items[:cut]), items[cut:])
            assert not u & v
            return l | r, u | v | {witness}, len(active)+s+t

        result, _, work = visit(empty, list(order))
        assert work <= (len(witnesses).bit_length()+6)*len(order)
        return result

    def check(order, rng, stats):
        candidates = sorted(cyclic, key=lambda x: (len(x), sorted(x)))
        if rng is not None:
            rng.shuffle(candidates)
        quotas = {ground, empty}
        for x in candidates:
            if rng is not None and rng.randrange(2) and all(not x & y or x <= y or y <= x for y in quotas):
                quotas.add(x)
        answer, d = solve(order, ground, empty, quotas)
        assert median(order, quotas) == answer
        stats['cases'] += 1
        stats['max_depth'] = max(stats['max_depth'], d)
        if height(cyclic-quotas) <= 1:
            stats['antichain'] += 1
            stats['antichain_split'] += int(d > 0)

    return check


def binary(cols):
    return instance(len(cols), lambda s: len(greedy(cols, (), s)))


if __name__ == '__main__':
    rng = Random(471)
    stats = Counter()
    for rest in product(range(4), repeat=3):
        check = binary((1, 2) + rest)
        for order in permutations(range(5)):
            check(order, rng, stats)
    print('rank two binary', dict(stats))
    stats = Counter()
    for _ in range(500):
        n = rng.randrange(1, 10)
        bits = rng.randrange(n+1)
        check = binary([rng.getrandbits(bits) for _ in range(n)])
        check(rng.sample(range(n), n), rng, stats)
    print('random binary', dict(stats))
    stats = Counter()
    check = instance(8, vamos)
    for order in permutations(range(8)):
        check(order, rng, stats)
    print('Vamos', dict(stats))
    # Successive parallel pairs force repeated splits with just the root quota.
    stats = Counter()
    binary([1, 1, 2, 2, 4, 4, 8, 8, 16, 16])(range(10), None, stats)
    assert stats['max_depth'] == 4
    print('parallel pairs', dict(stats))
