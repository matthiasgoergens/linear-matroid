"""Exact sample averages for transversal nomination. Label 0 is cheapest."""
from itertools import combinations_with_replacement
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def minimum(row, removed):
    rest = row & ~removed
    return rest & -rest


def greedy(incidence, sample):
    """Match each new label by an augmenting path, keeping earlier winners."""
    owner = {}

    def augment(x):
        for i in bits(incidence[x] & sample):
            if i in seen:
                continue
            seen.add(i)
            if i not in owner or augment(owner[i]):
                owner[i] = x
                return True
        return False

    winners = 0
    for x in range(len(incidence)):
        seen = set()
        if augment(x):
            winners |= 1 << x
    return winners


def nominees(rows, removed):
    result = 0
    for row in rows:
        result |= minimum(row, removed)
    return result


def check(n, rows, hidden_sets):
    m = len(rows)
    samples = range(1 << m)
    incidence = [sum(1 << i for i, row in enumerate(rows) if row & (1 << x))
                 for x in range(n)]
    winners = [greedy(incidence, s) for s in samples]
    numerator = 0
    for s, f in enumerate(winners):
        numerator += 3 ** (m - s.bit_count()) * nominees(rows, f).bit_count()
        for i, row in enumerate(rows):
            if s & (1 << i):
                continue
            enlarged = winners[s | (1 << i)]
            assert f & ~enlarged == 0
            assert (enlarged ^ f).bit_count() <= 1
            # Check every possible target in row i, independent of H.
            added = (enlarged ^ f) & row
            assert not added or added == minimum(row, f), (rows, s, i)

    for hidden in hidden_sets:
        targets = [minimum(row, hidden) for row in rows]
        # All sampled targets together dominate any choice of representatives.
        sampled = [0] * len(samples)
        for s in samples:
            i = s & -s
            if i:
                sampled[s] = sampled[s ^ i] | targets[i.bit_length() - 1]
            missed = sampled[s] & ~winners[s]
            assert missed.bit_count() <= (hidden & winners[s]).bit_count(), (rows, s, hidden)
        g = sampled[-1].bit_count()
        # a = 1/4, so each sample has mass 3^(m-|S|) / 4^m.
        expected_cost_num = sum(
            3 ** (m - s.bit_count()) * (f.bit_count() + 4 * (hidden & f).bit_count())
            for s, f in enumerate(winners))
        assert numerator + expected_cost_num >= 4**m * g, (rows, hidden)
        assert 4 * numerator >= 4**m * (4*g - 16*hidden.bit_count() - m), (rows, hidden)


if __name__ == '__main__':
    # Smaller families pad with empty rows, but test the size-dependent bound
    # independently for every m. All weight orders are covered by relabelling.
    n = 4
    count = 0
    for m in range(1, 5):
        for rows in combinations_with_replacement(range(1 << n), m):
            check(n, rows, range(1 << n))
            count += 1
    print(count, 'families on four labels, every hidden set and sample')
    rng = Random(790)
    for _ in range(400):
        n = rng.randint(5, 22)
        m = rng.randint(5, 10)
        p = rng.random()
        rows = [sum(1 << x for x in range(n) if rng.random() < p) for _ in range(m)]
        check(n, rows, [0, rng.getrandbits(n), 1 << rng.randrange(n)])
    print('400 random families, three hidden sets each, every sample')
    # Nontrivial positive RHS even with hidden blockers in every row.
    for m in range(7, 13):
        rows = [1 | (1 << (i + 1)) for i in range(m)]
        check(m + 1, rows, [1])
    print('6 shared-blocker families with positive lower bound')
