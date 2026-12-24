"""Exhaustive row sampling with private dummy keys at the thresholds.

Real keys are indexed from cheapest to dearest. A target t accepts
precisely its neighbours with indices below t. Dummy ties go before
the corresponding real key and break by row index among dummies.
"""
from random import Random

from check_repeat_rows import canonical, incidence, indices
from check_transversal_nomination import greedy


def check(n, rows, targets):
    m = len(rows)
    real = (1 << n) - 1
    samples = range(1 << m)
    columns = incidence(n, rows) + [1 << i for i in range(m)]
    order = sorted(range(n+m), key=lambda x:
                   (x, 1, x) if x < n else (targets[x-n], 0, x))
    sorted_columns = [columns[x] for x in order]
    cheap = [row & ((1 << t)-1) for row, t in zip(rows, targets)]
    nu = greedy(incidence(n, cheap), (1 << m)-1).bit_count()
    winners = []
    mates = []
    for s in samples:
        sorted_basis = greedy(sorted_columns, s)
        f = sum(1 << order[j] for j in indices(sorted_basis))
        assert f.bit_count() == s.bit_count()
        winners.append(f)
        # This choice uses only the original labelled graph and the basis.
        mates.append(canonical(columns, s, f))

    load = [0]*n
    included = [0]*n
    reported = selected = 0
    for s, f in enumerate(winners):
        # For p=1/4, multiply probabilities by 4**m throughout.
        weight = 3**(m-s.bit_count())
        keys = f & real
        for x in indices(keys):
            included[x] += weight
        reports = 0
        for i in range(m):
            enlarged = s | (1 << i)
            g = winners[enlarged]
            assert not f & ~g
            if g & (1 << (n+i)):
                # No edge from this unreported row escapes the cover.
                assert not cheap[i] & ~keys
                continue
            reports += 1
            x = mates[enlarged][i]
            assert x < n and cheap[i] & (1 << x)
            load[x] += weight
        assert reports + keys.bit_count() >= nu
        reported += reports*weight
        selected += keys.bit_count()*weight
    assert reported == 4*selected
    for x in range(n):
        # In fact each sampled real key is used exactly once.
        assert load[x] == 4*included[x]


if __name__ == "__main__":
    check(2, [3, 3, 0], [0, 1, 2])
    check(4, [15]*6, [2]*6)
    rng = Random(1983)
    count = 0
    for _ in range(1000):
        n = rng.randrange(1, 10)
        rows = [rng.getrandbits(n) for _ in range(rng.randrange(1, 8))]
        targets = [rng.randrange(n+1) for _ in rows]
        check(n, rows, targets)
        count += 1 << len(rows)
    print("1000 random systems, sample masks:", count)
