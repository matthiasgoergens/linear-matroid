"""Check adaptive quantile tests on a menu of plans with every block cut."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb, log, prod
from random import Random

from check_boundary import greedy


@dataclass
class Cut:
    answer: frozenset
    live: dict
    thresholds: dict


def plan(cols, rng, order, sample, tilt):
    n = len(cols)
    basis = greedy(cols, (), rng.sample(order, n))
    count = rng.randint(1, min(4, n))
    blocks = list(range(count)) + [rng.randrange(count) for _ in range(n-count)]
    rng.shuffle(blocks)
    cuts, errors = [], []
    for mask in range(1 << count):
        red = {i for i in order if (mask >> blocks[i]) & 1}
        center = basis & red
        forced = basis - red
        active = center | (set(order) - basis - red)
        answer = frozenset(greedy(cols, forced, (i for i in order if i in active)))
        errors.append(len(answer - center))
        raw = {}
        for guess in combinations(sorted(active), len(center)):
            if len(greedy(cols, forced, guess)) == len(center):
                d = frozenset(guess)
                j = len(d - center)
                raw[d] = Fraction(1, 4**j * comb(n, 2*j))
        norm = sum(raw.values())
        assert 1 <= norm <= Fraction(4, 3)
        live = {d: v/norm for d, v in raw.items()}
        if tilt is not None:
            base = 1 / (1 - tilt / 2)
            prior = live
            live = {d: w / base**len(d - center) for d, w in prior.items()}
            live[frozenset(center)] += 1 - sum(live.values())
            assert sum(w * base**len(d-center) for d, w in live.items()) <= 2
            for d in live:
                assert live[d] * base**len(d-center) >= prior[d]
                assert base**len(answer-center) / base**len(answer-d) <= base**len(d-center)
        thresholds = {}
        for d in raw:
            row = [-1]*n
            for x in active - d:
                for i, y in enumerate(sample):
                    if y in d and (d - {y}) | {x} in raw:
                        row[x] = i
            thresholds[d] = row
        cuts.append(Cut(answer, live, thresholds))
    assert max(errors)*len(cuts) <= 4*sum(errors)
    return cuts


def trial(cols, rng, p, tau, tilt=False):
    n = len(cols)
    order = rng.sample(range(n), n)
    position = {x: i for i, x in enumerate(order)}
    sample = [x for x in order if rng.random() < p]
    plans = [plan(cols, rng, order, sample, p if tilt else None) for _ in range(rng.randint(1, 4))]
    num = len(plans)
    h = log(num) + min(sum(-log(c.live[c.answer]) for c in cuts)/len(cuts)
                       for cuts in plans)
    weights = [Fraction(1, num)]*num
    comparisons = removals = caps = 0
    for _ in range(n):
        x = rng.randrange(n)
        before = sum(weights)
        triples = []
        for w, cuts in zip(weights, plans):
            for c in cuts:
                scale = w / (before * len(cuts) * sum(c.live.values()))
                for d, prior in c.live.items():
                    triples.append((c.thresholds[d][x], prior*scale, c, d))
        triples.sort(key=lambda row: row[0], reverse=True)
        assert sum(row[1] for row in triples) == 1
        violation = sum(weight for i, weight, _, _ in triples
                        if i >= 0 and position[x] < position[sample[i]])

        # Each successful probe consumes a fresh prefix of the original mass.
        start = 0
        chunk = removed = Fraction(0)
        for j, (i, weight, _, _) in enumerate(triples):
            chunk += weight
            if chunk < tau:
                continue
            if i < 0:
                break
            comparisons += 1
            if position[x] >= position[sample[i]]:
                break
            removed += chunk
            chunk = Fraction(0)
            start = j+1
            removals += 1
        assert violation <= removed + tau
        old = [[sum(c.live.values()) for c in cuts] for cuts in plans]
        for _, _, c, d in triples[:start]:
            del c.live[d]
        for i, cuts in enumerate(plans):
            assert all(c.answer in c.live for c in cuts)
            new = [sum(c.live.values()) for c in cuts]
            weights[i] *= sum(v/u for v, u in zip(new, old[i])) / len(cuts)
            cap = Fraction(1)
            product = prod(new)
            while (cap/2)**len(cuts) >= product:
                cap /= 2
            caps += weights[i] > cap/num
            weights[i] = min(weights[i], cap/num)
            assert product <= (num * weights[i])**len(cuts) <= 2**len(cuts)*product
        assert sum(weights) <= before * (1-removed)
    # Only threshold probes, excluding the initial sort.
    assert comparisons <= n + h / float(tau) + 1e-10
    return sum(map(len, plans)), comparisons, removals, caps


if __name__ == '__main__':
    rng = Random(4862)
    total = probes = hits = capped = 0
    for _ in range(500):
        n = rng.randint(2, 9)
        r = rng.randint(0, n)
        cols = [1 << j for j in range(r)] + [rng.randrange(1 << r) for j in range(n-r)]
        p = rng.choice([0, 1, rng.random()])
        tau = Fraction(1, rng.choice([1, 4, 16, 64, 256]))
        cuts, count, removed, caps = trial(cols, rng, p, tau)
        total += cuts
        probes += count
        hits += removed
        capped += caps
    print(f'500 menus passed with {total} cuts, {probes} probes, {hits} successful probes and {capped} caps')

    for _ in range(250):
        n = rng.randint(2, 9)
        r = rng.randint(1, n-1)
        cols = [1 << j for j in range(r)] + [rng.randrange(1 << r) for j in range(n-r)]
        trial(cols, rng, Fraction(rng.randint(1, 8), 8), Fraction(1, 128), tilt=True)
    print('250 tilted menus passed with exact moment checks')
