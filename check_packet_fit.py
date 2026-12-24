"""Exhaustive checks of the noisy packet cutoff, including adversarial ties.

Use every uniform sample size. Any independent Bernoulli rate gives a
mixture of these laws. All accumulated expectations use integer counts.
The unknown binary word is listed cheapest first.
"""
from fractions import Fraction
from itertools import product
from math import comb


def fits(word, sample):
    """Return (errors on retired labels, gap) for each optimal sampled cut."""
    cost = sum(word[x] for x in sample)
    best, outcomes = cost + 1, []
    for k in range(len(sample)+1):
        if k:
            cost += 1 - 2*word[sample[k-1]]
        if cost < best:
            best, outcomes = cost, []
        if cost == best:
            left = sample[k-1]+1 if k else 0
            right = sample[k] if k < len(sample) else len(word)
            wrong = left - sum(word[:left]) + sum(word[right:])
            outcomes.append((wrong, right-left))
    return outcomes


def check(n):
    cases = ties = 0
    peak = Fraction()
    groups = [[] for _ in range(n+1)]
    for bits in product(range(2), repeat=n):
        sample = tuple(i for i, x in enumerate(bits) if x)
        gap = max(b-a-1 for a, b in zip((-1,)+sample, sample+(n,)))
        groups[len(sample)].append((sample, gap))
    for word in product(range(2), repeat=n):
        e = min(word[:k].count(0) + sum(word[k:])
                for k in range(n+1))
        for m, group in enumerate(groups):
            first = last = worst = unassigned = max_gaps = 0
            for sample, gap in group:
                options = fits(word, sample)
                first += options[0][0]
                last += options[-1][0]
                worst += max(errors for errors, _ in options)
                left = max(length for _, length in options)
                assert left <= gap
                unassigned += left
                max_gaps += gap
                cases += 1
                ties += len(options) > 1
            assert unassigned <= max_gaps
            assert max(first, last) <= worst <= 3*e*comb(n, m), (word, m, worst)
            if e:
                peak = max(peak, Fraction(worst, e*comb(n, m)))
    return cases, ties, peak


if __name__ == '__main__':
    totals = [check(n) for n in range(11)]
    print('word/sample pairs', sum(c for c, _, _ in totals),
          'ties', sum(t for _, t, _ in totals),
          'peak expected errors per exception', max(p for _, _, p in totals))
