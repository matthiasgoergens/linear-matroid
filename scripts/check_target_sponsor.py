"""Exact target sampling, turnover and rank padding on binary matroids."""
from random import Random
from check_batch_compression import greedy
from check_release_screen import subsets


def check(cols, order, rules):
    b = frozenset(range(3))
    ground = frozenset(order)
    releases = {u: greedy(cols, order, b-u, ground) for u in subsets(b)}
    samples = subsets(ground)
    counts = [0, 0, 0]
    for rule in rules:
        rows = {s: rule(s) for s in samples}
        score = {s: len(releases[rows[s]] & s) for s in samples}
        left = right = 0
        for s in samples:
            r = rows[s]
            reports = set().union(*(releases[r|j] for j in subsets(b-r) if len(j) <= 2))
            forced = {x for x in ground if x in releases[rows[s|{x}]]}
            assert forced <= reports <= releases[b]
            for x in ground-s:
                more = rows[s|{x}]
                assert len(more-r) <= 2 and len(r-more) <= 2
                assert -2 <= score[s|{x}]-score[s] <= 3
                counts[0] += int(bool(r-more))
            mass = 2**len(ground-s)  # product measure, p=1/3
            left += 3*mass*score[s]
            right += mass*len(forced)
            for u in subsets(r):
                t = greedy(cols, order, b-u, s)
                pad = greedy(cols, order, (b-u)|t, u)
                assert len(t)+len(pad) == len(u)
                h = releases[u-pad]
                assert h <= releases[r] and h & s <= t
                assert len(h-t) <= len(releases[u]-s)
                assert score[s] >= len(t)-len(h-t)
                counts[1] += int(bool(pad))
                counts[2] += int(len(s) > len(t) and bool(t))
        assert left == right
    return counts


if __name__ == '__main__':
    rng = Random(2648)
    total = [0]*3
    for _ in range(200):
        cols = [1, 2, 4] + [rng.randrange(8) for _ in range(4)]
        order = rng.sample(range(7), 7)
        jobs = [frozenset(rng.sample(range(3), 2)) for _ in order]
        rules = [lambda s: frozenset().union(*(jobs[x] for x in s)),
                 lambda s: jobs[min(s, key=order.index)] if s else frozenset()]
        stats = check(cols, order, rules)
        total = [a+b for a, b in zip(total, stats)]
    print('200 inputs, two policies, 128 samples each. Revocations, padding, dependence:', total)
    assert min(total) > 0
