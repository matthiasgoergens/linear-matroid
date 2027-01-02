"""Test individual ballots by full predecessor masks and a weighted tournament."""
from itertools import permutations
from random import Random
from check_probe_pool import bits, check, larger


def ballot(y, Y, X, before, u, v):
    f = g = 0
    for z in bits(Y ^ y):
        if before(z, y):
            f |= z
        else:
            g |= z
    cost = 0
    while u[f | y] > u[f] and v[g | y] > v[g]:
        x = next(x for x in bits(X) if u[f | x] > u[f] and v[g | x] > v[g])
        if before(x, y):
            f |= x
        else:
            g |= x
        cost += 1
    assert cost <= Y.bit_count()
    return 0 if u[f | y] == u[f] else 1


def audit(m, u, high, stats, d=3):
    X = (1 << d)-1
    E = (1 << (d+m))-1
    Y = E ^ X
    v = [s.bit_count()+high[E ^ s]-d for s in range(E+1)]
    for y in bits(Y):
        rest = E ^ y
        for mask in range(1 << (d+m)):
            if mask & y:
                continue
            side = ballot(y, Y, X, lambda x, _: bool(mask & x), u, v)
            w, pred = (u, mask) if side == 0 else (v, rest ^ mask)
            assert w[pred | y] == w[pred]
            stats['ballots'] += 1
    stats['tables'] += 1


def grouped(entries, dist, play):
    """play(a,b,k,level) retains one at distance >4k. level budgets confidence."""
    groups = {}
    for a, k in entries:
        r = 1
        while r < k:
            r *= 8
        groups.setdefault(r, []).append(a)
    incumbent = None
    for stage, r in enumerate(sorted(groups)):
        active = groups[r]
        saved = []
        level = 0
        while active:
            later, unmatched = [], []
            while active:
                a = active.pop()
                j = next((i for i, b in enumerate(active) if dist(a, b) > 4*r), None)
                if j is None:
                    unmatched.append(a)
                else:
                    later.append(play(a, active.pop(j), r, level))
            if unmatched:
                saved.append(unmatched[0])
            active = later
            level += 1
        while True:
            pair = next(((a,b) for a,b in permutations(saved, 2) if dist(a,b) > 20*r), None)
            if pair is None:
                break
            a, b = pair
            saved.remove(b if play(a,b,5*r,level) == a else a)
        new = saved[0]
        if incumbent is None:
            incumbent = new
        elif dist(incumbent, new) > 100*r:
            incumbent = play(incumbent, new, 25*r, len(groups)-stage)
    return incumbent


def tournament():
    # Bases of a direct sum of pairs, true winner mask encoded by zero.
    rng = Random(7543)
    dist = lambda a, b: (a ^ b).bit_count()
    for _ in range(1000):
        entries = [(rng.getrandbits(8192), rng.choice([0, 1, 4, 64, 512]))
                   for _ in range(rng.randrange(1, 80))]
        budget = rng.choice([0, 1, 2, 8, 64])
        good = (1 << budget)-1
        entries.insert(rng.randrange(len(entries)+1), (good, budget))

        def play(a, b, k, level):
            assert dist(a,b) > 4*k
            if a.bit_count() <= k:
                return a
            if b.bit_count() <= k:
                return b
            return rng.choice([a,b])

        ans = grouped(entries, dist, play)
        assert ans.bit_count() <= 1000*max(1,budget)
    print('1000 grouped tournaments with simulated successful protection')


if __name__ == '__main__':
    check(audit)
    larger(audit)
    tournament()
