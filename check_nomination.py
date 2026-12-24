"""Check the suspended nomination reduction, including exact dual sample means."""
from itertools import permutations
from random import Random
from check_boundary import greedy
from check_repair import optimum


def check(cols, r, order, rounds, samples):
    b = set(range(r))
    truth = greedy(cols, (), order)
    cuts = [{i} | {x for x in order if x >= r and cols[x] >> i & 1}
            for i in range(r)]
    suspended = set()
    score = 0
    for j in range(rounds):
        representatives = {}
        for i, cut in enumerate(cuts):
            winner = min(cut - suspended, key=order.index)
            representatives[winner] = i
        w = set(representatives)
        score = max(score, len(w) - 3*len(suspended))
        good = sum(sum(order.index(x) < order.index(i) for x in cut) <= j
                   for i, cut in enumerate(cuts))
        assert good <= 4**j * score
        c = b - set(representatives.values())
        core = w | suspended
        assert greedy(cols, c, [x for x in order if x not in suspended]) == w
        projected = greedy(cols, c, order)
        assert projected <= truth
        assert greedy(cols, c, [x for x in order if x in core]) == projected
        if samples:
            def dual(z):
                return len(z) + len(greedy(cols, c, core - z)) - len(w)

            rev = [x for x in reversed(order) if x in core]
            total = 0
            for mask in range(1 << len(rev)):
                sample = [x for i, x in enumerate(rev) if mask >> i & 1]
                f = optimum(dual, sample)
                prefix, forced = set(), set()
                for x in rev:
                    if dual(prefix | {x}) == len(prefix):
                        forced.add(x)
                    if x in f:
                        prefix.add(x)
                assert forced <= truth
                total += len(forced) - len(sample)
            assert 2*total >= (len(w) - 3*len(suspended)) * (1 << len(rev))
        suspended.update(w - b)


def mixed(cols, rows, order, rounds):
    supports = [{x for x in order if (cols[x] & a).bit_count() % 2} for a in rows]
    target = set().union(*(set(sorted(cut, key=order.index)[:rounds]) for cut in supports))
    truth = greedy(cols, (), order)
    h = set()
    score = 0
    for _ in range(rounds):
        reps = {min(cut - h, key=order.index): a for a, cut in zip(rows, supports) if cut - h}
        projected = [sum(((x & a).bit_count() % 2) << j for j, a in enumerate(reps.values()))
                     for x in cols]
        w = set(reps)
        assert greedy(projected, (), [x for x in order if x not in h]) == w
        opt = greedy(projected, (), order)
        assert opt <= truth
        assert greedy(projected, (), [x for x in order if x in w | h]) == opt
        score = max(score, len(w) - 3*len(h))
        h.update(w)
    assert target <= h
    assert 3*len(target) <= (4**rounds - 1)*score


if __name__ == '__main__':
    for m in range(64):
        for seq in permutations(range(5)):
            check([1, 2, 4, m & 7, m >> 3], 3, seq, 3, True)
    rng = Random(427)
    for _ in range(500):
        r = rng.randrange(4, 32)
        cols = [1 << i for i in range(r)] + [rng.getrandbits(r) for _ in range(r)]
        check(cols, r, rng.sample(range(2*r), 2*r), 5, False)
    for _ in range(1000):
        r = rng.randrange(1, 20)
        cols = [rng.getrandbits(r) for _ in range(2*r)]
        rows = [rng.getrandbits(r) for _ in range(3*r)]
        mixed(cols, rows, rng.sample(range(2*r), 2*r), 4)
    print('1000 mixed-row projections passed')
    print('7680 exhaustive cases with all dual samples and 500 larger cases passed')
