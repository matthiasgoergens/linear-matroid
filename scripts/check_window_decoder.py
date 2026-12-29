"""Audit window decoding. Labels are numbered in true cheap-first order."""
from itertools import product
from random import Random


def rank(columns, mask):
    basis = {}
    for i, column in enumerate(columns):
        if mask >> i & 1:
            while column and column.bit_length() in basis:
                column ^= basis[column.bit_length()]
            if column:
                basis[column.bit_length()] = column
    return len(basis)


def audit(columns, intervals):
    E = (1 << len(columns)) - 1
    r = [rank(columns, mask) for mask in range(E+1)]

    def greedy(contracted, keep):
        chosen = 0
        for i in range(len(columns)):
            bit = 1 << i
            if keep & bit and r[contracted | bit] > r[contracted]:
                chosen |= bit
                contracted |= bit
        return chosen

    truth = greedy(0, E)
    start, end = zip(*intervals)
    last = [s-1 for s in start]
    for t in range(1, max(end)+1):
        expired = sum(1 << i for i, b in enumerate(end) if b < t)
        active = sum(1 << i for i, (a, b) in enumerate(intervals) if a <= t <= b)
        local = greedy(expired, active)
        for i in range(len(columns)):
            if local >> i & 1:
                assert last[i] == t-1
                last[i] = t

    cases = errors = harmless = tight = 0
    for Z in range(E+1):
        good = E ^ Z
        labels = [i for i in range(len(columns)) if good >> i & 1]
        if any(end[x] < start[y] for x in labels for y in labels if y < x):
            continue
        cases += 1
        lower, upper = greedy(Z, good), greedy(0, good)
        gap = r[Z] + r[good] - r[E]
        assert (upper ^ lower).bit_count() == gap
        decoded = 0
        worst = 0
        for x in labels:
            def bit(k):
                return k >= start[x] and all(start[y] <= k for y in labels if y < x)

            exact = bit(last[x])
            decoded |= int(exact) << x
            correct = bool(truth >> x & 1)
            # The score separates by label. Taking the per-label maximum
            # covers all simultaneous forecasts, including adversarial ones.
            scores = []
            for k in range(start[x]-1, end[x]+1):
                estimate = bit(k)
                charged = estimate != exact
                assert charged <= (k != last[x])
                harmless += k != last[x] and not charged
                scores.append(int(estimate != correct) - int(charged))
            worst += max(scores)
        assert not lower & ~decoded and not decoded & ~upper
        assert not lower & ~truth and not (truth & good) & ~upper
        misses = ((decoded ^ truth) & good).bit_count()
        assert misses <= gap and worst <= gap
        errors += misses
        tight += 0 < gap == misses
    return cases, errors, harmless, tight


if __name__ == '__main__':
    totals = [audit(cols, intervals)
              for cols in product(range(4), repeat=3)
              for intervals in product(((1, 1), (1, 2), (2, 2)), repeat=3)]
    rng = Random(917)
    for _ in range(500):
        n, dim, t = rng.randint(2, 8), rng.randint(1, 6), rng.randint(1, 7)
        cols = [rng.randrange(1 << dim) for _ in range(n)]
        intervals = [sorted((rng.randint(1, t), rng.randint(1, t))) for _ in range(n)]
        totals.append(audit(cols, intervals))
    cases, errors, harmless, tight = map(sum, zip(*totals))
    assert tight and harmless
    print(f"{len(totals)} instances, {cases} valid bad sets, {errors} exact-count "
          f"errors, {tight} tight positive bounds, {harmless} harmless wrong counts.")
