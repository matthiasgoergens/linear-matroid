"""Check prediction selection on nested samples, using direct scans for batch calls."""
from collections import Counter
from fractions import Fraction
from random import Random

from check_batch_repair import scan
from check_boundary import greedy
from check_exchange_boundary import subsets


def solve(order, option, live):
    columns, ref = option
    got = greedy(columns, ref - live, (x for x in order if x in live))
    assert len(got) == len(ref & live)
    return 1 + len(got - ref)**2, got


def audit(order, option, stats):
    """Exhaust the outer sample masks and every fair thinning of each mask."""
    columns, ref = option

    def rank(items):
        return len(greedy(columns, (), items))

    scores = {}
    for live in subsets(order):
        score, got = solve(order, option, live)
        assert got == scan(rank, ref - live, [x for x in order if x in live])
        scores[live] = score
        inverse = Fraction()
        for child in subsets(live):
            assert scores[child] <= score
            inverse += Fraction(score, scores[child])
        assert inverse <= 64 * (1 << len(live))
        stats['moment checks'] += 1
    return scores


def check(order, options, samples, stats, tables=None):
    assert samples[0] == frozenset(order) and not samples[-1]
    assert all(y <= x for x, y in zip(samples, samples[1:]))
    ids = range(len(options))
    # The following complete tables are used only by the audit.
    costs = [[tab[s] for tab in tables] if tables is not None else
             [solve(order, opt, s)[0] for opt in options] for s in samples]
    retained = set(ids)
    for j in reversed(range(len(samples)-1)):
        reports = {i: solve(order, options[i], samples[j]) for i in retained}
        low = min(v for v, _ in reports.values())
        retained = {i for i, (v, _) in reports.items() if v <= (1 << (j+1))*low}
        stats['discarded'] += len(reports) - len(retained)
        assert retained
        for i in retained:
            assert reports[i][0] == costs[j][i]
    best = min(retained, key=lambda i: reports[i][0])
    result, basis = reports[best]
    assert basis == greedy(options[best][0], (), order)
    optimum = min(costs[0])
    factor = path = Fraction(1)
    for t in range(1, len(samples)):
        assert all(a >= b for a, b in zip(costs[t-1], costs[t]))
        path *= max(Fraction(a, b) for a, b in zip(costs[t-1], costs[t]))
        factor += path / (1 << (t+1))
    assert result <= optimum * factor
    # Simulate one capped call. A score over the cutoff reveals only overflow.
    capped = {}
    for i in ids:
        score, got = solve(order, options[i], samples[0])
        if score <= result:
            capped[i] = score, got
    exact = min(v for v, _ in capped.values())
    assert exact == optimum
    assert {i for i, (v, _) in capped.items() if v == exact} == {
        i for i in ids if costs[0][i] == optimum}
    stats['tasks'] += 1
    stats['lost best'] += result > optimum
    return optimum, result


if __name__ == '__main__':
    stats = Counter()
    rng = Random(375)
    # Five parallel pairs. The first forecast misses two, the second three.
    # On the first two pairs only, scores are 5 and 1, so the first is discarded.
    cols = [1, 2, 4, 8, 16] * 2
    forecasts = [(cols, frozenset(b)) for b in ((5, 6, 2, 3, 4), (0, 1, 7, 8, 9))]
    assert check(range(10), forecasts,
                 [frozenset(range(10)), frozenset((0, 1, 5, 6)), frozenset()],
                 stats) == (5, 10)

    for _ in range(60):
        n = rng.randrange(4, 9)
        order = rng.sample(range(n), n)
        tasks = []
        for same in (True, False):
            options = []
            for i in range(rng.randrange(2, 6)):
                if not i or not same:
                    rank = rng.randrange(1, n)
                    cols = [rng.randrange(1 << rank) for _ in order]
                ref = frozenset(greedy(cols, (), rng.sample(order, n)))
                options.append((cols, ref))
            tasks.append((options, [audit(order, opt, stats) for opt in options]))
        for _ in range(20):
            masks = [frozenset(order)]
            while masks[-1]:
                masks.append(frozenset(x for x in masks[-1] if rng.randrange(2)))
            for options, tables in tasks:
                check(order, options, masks, stats, tables)
    print(dict(stats))
