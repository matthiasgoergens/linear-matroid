"""Exhaust the uniform-block sorting lemma for every rank through four.

Relabel the padded plan so pivot i has row i and outsider r+i. A cover
induces a subset of erased pairs. Allow all such subsets, discarding both
endpoints even for a single covered label. This only weakens the tests.
"""
from itertools import permutations


def longest_prefix(rows, cols, keep):
    """Return the maximum original length passing after pair erasures."""
    for j, i in enumerate(keep):
        tail = keep[j+1:]
        reciprocal = all(rows[y] < rows[i] and cols[i] < cols[y] for y in tail)
        # Even allow separation without its two endpoint tests.
        separated = all(rows[y] < cols[z] for y in tail for z in tail)
        if not (reciprocal or separated):
            return i
    return len(rows)


def check(r):
    subsets = [tuple(i for i in range(r) if mask >> i & 1)
               for mask in range(1 << r)]
    cases = prefixes = nontrivial = 0
    for weights in permutations(range(2*r)):
        rows, cols = weights[:r], weights[r:]
        k = sum(w >= r for w in rows)
        for keep in subsets:
            c = r - len(keep)
            length = longest_prefix(rows, cols, keep)
            # Shorter valid lengths ask for a prefix of this same witness.
            m = max(0, min(k, length) - c)
            witness = keep[:m]
            assert len(witness) == m and all(i < length for i in witness)
            assert all(rows[i] > rows[j] and cols[i] < cols[j]
                       for i, j in zip(witness, witness[1:])), (weights, keep, length)
            cases += 1
            prefixes += length + 1  # includes the empty plan
            nontrivial += m >= 2
    return cases, prefixes, nontrivial


if __name__ == '__main__':
    print('rank, order/erasure cases, valid lengths, cases forcing at least two pairs')
    for rank in range(1, 5):
        print(rank, *check(rank))
