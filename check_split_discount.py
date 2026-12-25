"""Deterministic interval search with a single discount per true label."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def mass(weights):
    return sum(weights.values(), Fraction())


def run(weights, truth, leaves, height, stats, rng):
    n = len(leaves)
    assert all(s.startswith(t) and len(s) == height for s, t in zip(leaves, truth))
    initial = mass(weights)
    true_weight = weights[truth]
    public, cached = ['']*n, ['']*n
    bounds = [[0, 1 << height] for _ in leaves]
    previous = stats.copy()
    ambiguous = set()
    while tuple(public) != truth:
        # A public request reveals continuation but not the answer.
        active = [i for i in range(n) if public[i] != truth[i]]
        i = rng.choice(active)
        p = public[i]
        weights = {t: v for t, v in weights.items()
                   if t[i].startswith(p) and len(t[i]) > len(p)}
        assert truth in weights
        if p == cached[i]:
            assert i not in ambiguous
            total = mass(weights)
            q = p
            while True:
                sides = [sum((w for t, w in weights.items()
                              if t[i].startswith(q + b)), Fraction()) for b in '01']
                if 2 * sum(sides) <= total:
                    break
                q += str(int(sides[1] > sides[0]))
            assert len(p) < len(q) <= height
            def compare(boundary):
                lo, hi = bounds[i]
                if hi <= boundary:
                    return True
                if lo >= boundary:
                    return False
                stats['comparisons'] += 1
                if int(leaves[i], 2) < boundary:
                    bounds[i][1] = boundary
                    return True
                bounds[i][0] = boundary
                return False

            lo = int(q, 2) << (height-len(q))
            hi = lo + (1 << (height-len(q)))
            if compare(lo) or not compare(hi):
                stats['miss'] += 1
                weights = {t: w for t, w in weights.items() if not t[i].startswith(q)}
                mid = int(p+'1', 2) << (height-len(p)-1)
                cached[i] = p + ('0' if compare(mid) else '1')
            else:
                stats['hit'] += 1
                cached[i] = q
                weights = {t: w if len(t[i]) > len(q) else w/2
                           for t, w in weights.items()
                           if q.startswith(t[i]) or t[i].startswith(q)}
                if q.startswith(truth[i]):
                    ambiguous.add(i)
                    stats['discount'] += 1
            assert truth in weights and 4*mass(weights) <= 3*total
        else:
            stats['free bits'] += 1
        public[i] = cached[i][:len(p)+1]
        assert truth[i].startswith(public[i])
        weights = {t: v for t, v in weights.items() if t[i].startswith(public[i])}
        assert weights[truth]*2**len(ambiguous) == true_weight
        stats['requests'] += 1

    bill = stats - previous
    steps = bill['hit'] + bill['miss']
    assert 4**steps * true_weight <= 3**steps * initial * 2**len(ambiguous)
    assert bill['comparisons'] <= 3*steps
    stats['runs'] += 1


if __name__ == '__main__':
    rng = Random(3112)
    stats = Counter()
    # Exhaust all completions of all pairs of paths at height three.
    strings = [''] + [format(z, f'0{d}b') for d in range(1, 4) for z in range(1 << d)]
    weights = {t: Fraction(rng.randint(1, 50)) for t in product(strings, repeat=2)}
    for leaf in product(strings[-8:], repeat=2):
        for lengths in product(range(4), repeat=2):
            truth = tuple(x[:d] for x, d in zip(leaf, lengths))
            run(weights, truth, leaf, 3, stats, rng)
    for _ in range(500):
        h, n = rng.randrange(1, 11), rng.randrange(1, 7)
        weights = {}
        for _ in range(rng.randint(1, 32)):
            t = tuple(format(rng.randrange(1 << h), f'0{h}b')[:rng.randrange(h+1)]
                      for _ in range(n))
            weights[t] = Fraction(rng.randrange(1, 250), rng.randrange(1, 12))
        truth = rng.choice(list(weights))
        leaves = [p + ''.join(rng.choices('01', k=h-len(p))) for p in truth]
        run(weights, truth, leaves, h, stats, rng)
    assert stats['discount'] and stats['miss'] and stats['hit']
    print(dict(stats))
