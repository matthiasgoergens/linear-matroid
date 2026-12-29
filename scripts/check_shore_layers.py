"""Exhaust layer simulations on small binary and uniform instances."""
from collections import Counter
from itertools import permutations, combinations
from random import Random

from check_drop_merge import bits, greedy, subsets
from check_future_trees import rank

rng = Random(15318)
stats = Counter()


def square_cover(f, c):
    for a in f:
        free = [x for x in bits(c & ~a) if a | x in f]
        for x, y in combinations(free, 2):
            if f[a | x] + f[a | y] > f[a] + f[a | x | y]:
                return False
    return True


def run(n, binary):
    full = (1 << n)-1
    req = {}
    for x in bits(full):
        req[x] = 0
        for y in req:
            if y != x and rng.randrange(4) == 0:
                req[x] |= req[y] | y
    cap = rng.randrange(1, n)
    cols = {x: rng.randrange(1, 16) for x in req}
    f = {a: rank(cols[x] for x in bits(a)) if binary else min(cap, a.bit_count())
         for a in subsets(full) if all(req[x] & ~a == 0 for x in bits(a))}
    c = max((s for s in subsets(full) if square_cover(f, s)), key=int.bit_count)
    if rng.randrange(2):
        c &= rng.randrange(1, full + 1)
    w = full ^ c
    if not w:
        return
    low = sum(x for x in bits(c) if not req[x] & w)
    high = sum(x for x in bits(c ^ low) if not any(req[y] & x for y in bits(w)))
    middle = c ^ low ^ high
    stats['middle'] += bool(middle)
    for pi in permutations(req):
        if not all(sum(pi[:i]) in f for i in range(n)):
            continue
        answer = greedy(f, pi)
        live, l, h, b = full, low, high, middle
        steps = 0
        while live != w:
            if b:
                layer = b
                b = 0
            elif l:
                layer = sum(x for x in bits(l) if not any(req[y] & x for y in bits(l)))
                l ^= layer
            else:
                layer = sum(x for x in bits(h) if not req[x] & h)
                h ^= layer
            block = w | layer
            # The transcript knows the full order on every block already processed.
            # Build all ideals in the resulting order by testing original prerequisites
            # and restricting the processed prefix order.
            old = full ^ live
            history = [x for x in pi if x & (old | w)]
            def consistent(a):
                fixed = a & (old | w)
                return not old or fixed == sum(history[:fixed.bit_count()])
            reduced = {}
            for a, r in f.items():
                if consistent(a):
                    s = a & live
                    value = r - sum(answer[x] for x in bits(a & old))
                    assert reduced.setdefault(s, value) == value
            assert square_cover(reduced, live ^ w)
            assert l in reduced and l | block in reduced
            middle_order = [x for x in pi if x & block]
            simulated = greedy(reduced, list(bits(l)) + middle_order + list(bits(h)))
            for x in bits(layer):
                assert simulated[x] == answer[x]
                stats['fixed bits'] += 1
            live ^= layer
            steps += 1
        stats['orders'] += 1
        stats['multilayer'] += steps > 1


def obstruction(m):
    core = list(range(m))
    # z is before all extras. Each extra requires every core item except a pair.
    for pair in combinations(core, 2):
        preds = set(core) - set(pair)
        assert len(preds)+1 == m-1
        assert all(len(preds | (set(core) - set(other)))+1 >= m
                   for other in combinations(core, 2) if other != pair)
    assert m*(m-1)//2 > 2*m


if __name__ == '__main__':
    for m in range(6, 17):
        obstruction(m)
    for t in range(120):
        run(6, t % 2)
    print(dict(stats))
