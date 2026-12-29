"""Check the frontier algorithm on all extensions of seeded small orders."""
from collections import Counter
from itertools import permutations
from random import Random

from check_drop_merge import bits, greedy, subsets
from check_future_trees import rank
from check_shore_layers import square_cover


def ideals(f, p, live, contracted=0):
    return {s: f[s | contracted] - f[contracted] for s in subsets(live)
            if all(not p[x] & live & ~s for x in bits(s))}


def simulate(f, req, w, pi, stats):
    p = req.copy()
    pos = {x: i for i, x in enumerate(pi)}
    truth = greedy(f, pi)
    c = sum(pi) ^ w
    m = w.bit_count()
    depth = {}
    for x in bits(c):
        depth[x] = 1 + max((depth[y] for y in bits(c & p[x])), default=0)
    h = max(depth.values(), default=0)
    extreme = greedy(f, [x for x in pi if x & w] + list(bits(c)))
    b = sum(x for x in bits(w) if extreme[x])
    fixed = sum(x for x in bits(c) if extreme[x])
    assert all(truth[x] == extreme[x] for x in bits(fixed | (w ^ b)))
    c ^= fixed
    # Retain just the fundamental circuit certificate of the restriction.
    for x in bits(w ^ b):
        p[x] |= sum(y for y in bits(b) if f[(b ^ y) | x] == f[b])

    def close():
        for x in pi:
            for y in bits(p[x]):
                assert pos[y] < pos[x]
                p[x] |= p[y]

    close()
    rounds = active = tests = cost = lost = 0
    while True:
        assert f[b | fixed] == f[b | fixed | c] == (b | fixed).bit_count()
        assert all(not p[x] & c for x in bits(b))
        assert square_cover(ideals(f, p, b | c, fixed), c)
        if not c:
            break
        front = sum(x for x in bits(c) if not p[x] & c)
        seen = retire = accept = 0
        for x in bits(front):
            d = sum(y for y in bits(b) if f[fixed | (b ^ y) | x] == f[fixed | b])
            k = sum(y for y in bits(d & ~p[x]) if all(not p[z] & y for z in bits(d)))
            assert not seen & k
            seen |= k
            for y in bits(k):
                if pos[y] < pos[x]:
                    assert truth[y]
            top = max(bits(x | k), key=pos.get)
            p[top] |= (x | k) ^ top
            assert truth[x] == (top != x)
            cost += k.bit_count()
            tests += bool(k)
            if top == x:
                lost += k.bit_count()
                accept |= k
                retire |= k
            else:
                assert not truth[top]
                accept |= x
                retire |= top
        close()
        fixed |= accept
        b ^= retire
        c ^= front
        rounds += 1
        active += bool(seen)
        assert lost <= m and cost <= m*active - active*(active-1)//2
        assert rounds <= h and tests <= m and cost <= m*h
    assert all(truth[x] == bool(x & (b | fixed)) for x in pi)
    stats['orders'] += 1
    stats['multiple rounds'] += rounds > 1
    stats['maxima'] += tests
    stats['repeated participation'] += cost > m
    return cost


def main():
    rng = Random(3654)
    stats = Counter()
    n = 6
    full = (1 << n)-1
    for i in range(180):
        req = {}
        for x in bits(full):
            req[x] = 0
            for y in bits(x-1):
                if rng.randrange(4) == 0:
                    req[x] |= req[y] | y
        cap = rng.randrange(1, n)
        cols = {x: rng.randrange(16) for x in req}
        f = {s: rank(cols[x] for x in bits(s)) if i % 2 else min(cap, s.bit_count())
             for s in subsets(full)}
        table = ideals(f, req, full)
        w = next((1 << j)-1 for j in range(1, n+1)
                 if square_cover(table, full ^ ((1 << j)-1)))
        for pi in permutations(req):
            if all(sum(pi[:j]) in table for j in range(n)):
                simulate(f, req, w, pi, stats)
    print(dict(stats))
    # Force a chain of successful challenges against a free basis.
    m = 5
    w = (1 << m)-1
    req = {x: (x-1) & ~w for x in bits((1 << (2*m))-1)}
    f = {s: min(m, s.bit_count()) for s in subsets(sum(req))}
    for pi in permutations(bits(w)):
        assert simulate(f, req, w, tuple(bits(w << m)) + pi, stats) == m*(m+1)//2


if __name__ == '__main__':
    main()
