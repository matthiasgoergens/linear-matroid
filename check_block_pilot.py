"""Exhaust small block samples with arbitrary interleavings of the labels.

Each block shares one eligibility set D. Its local term is the number
of visible labels capped at k, multiplied by the indicator D is still
incomplete. A new label contributes one just when below k and incomplete.
A hidden bit contributes minus the capped count if it completes D and
zero otherwise. Both marginals decrease weakly as the other bits grow.
"""
from random import Random


def increments(order, quotas, active, cost, sample, q):
    """Minimise over all hidden states at each sampled prefix."""
    values = cost.copy()
    previous = min(values)
    counts = [0] * len(quotas)
    result = []
    for b in order:
        if not sample >> b & 1 or counts[b] >= quotas[b]:
            result.append(0)
            continue
        counts[b] += 1
        for z in active[b]:
            values[z] += q
        current = min(values)
        assert 0 <= current - previous <= q
        result.append(current - previous)
        previous = current
    return result


def check(h, coverage, sizes, order, quotas, eligibility):
    blocks = len(sizes)
    states = range(1 << h)
    cost = [sum(w for mask, w in coverage if mask & z) for z in states]
    active = [[z for z in states if d & ~z] for d in eligibility]
    full = increments(order, quotas, active, cost, (1 << blocks) - 1, 1)
    samples = range(1 << blocks)
    for q in (2, 4, 8):
        # Each mass is an integer numerator with common denominator q^blocks.
        mass = [(q - 1) ** (blocks - s.bit_count()) for s in samples]
        errors = []
        for s in samples:
            pilot = increments(order, quotas, active, cost, s, q)
            row = [0] * blocks
            for b, x, y in zip(order, pilot, full):
                if s >> b & 1:
                    row[b] += abs(x - q * y)
            errors.append(row)
        total = 0
        for b in range(blocks):
            sampled = sum(mass[s] * errors[s][b] for s in samples)
            augmented = sum(mass[s] * errors[s | (1 << b)][b] for s in samples)
            assert augmented == q * sampled
            total += sampled
        assert total**2 <= q**(2 * blocks) * (q - 1) * h * sum(m*m for m in sizes)
    return 3 * len(samples)


def main():
    rng = Random(73034)
    trials = 500
    samples = 0
    for _ in range(trials):
        h = rng.randint(1, 5)
        coverage = [(rng.randrange(1, 1 << h), rng.randint(1, 4))
                    for _ in range(rng.randint(1, 2 * h))]
        sizes = [rng.randint(1, 4) for _ in range(rng.randint(1, 6))]
        order = [b for b, m in enumerate(sizes) for _ in range(m)]
        rng.shuffle(order)
        quotas = [rng.randint(1, m) for m in sizes]
        eligibility = [rng.randrange(1, 1 << h) for _ in sizes]
        samples += check(h, coverage, sizes, order, quotas, eligibility)
    print(f"{trials} instances, {samples} weighted block samples passed")


if __name__ == "__main__":
    main()
