"""Check the two contraction certificates on all labelled binary 3 x 5 matrices.

Weights increase by column index. Enumerating all labelled matrices covers
every order, including loops, repeated columns and rank-deficient examples.
The complementary pass uses the dual rank formula and the reverse order.
"""
from itertools import product


def rank_table(columns):
    spans = [{0}]
    for col in columns:
        spans += [s | {v ^ col for v in s} for s in spans]
    return [len(s).bit_length() - 1 for s in spans]


def greedy_after_contraction(rank, n, reverse=False):
    # For every possible contracted set, compute the greedy answer
    # on its complement. Use bit masks for both sets.
    out = []
    order = range(n - 1, -1, -1) if reverse else range(n)
    for prior in range(1 << n):
        result = 0
        for i in order:
            bit = 1 << i
            if rank[prior | bit] > rank[prior]:
                result |= bit
            prior |= bit
        out.append(result)
    return out


def check(columns):
    n = len(columns)
    full = (1 << n) - 1
    rank = rank_table(columns)
    dual = [a.bit_count() + rank[full ^ a] - rank[full] for a in range(full + 1)]
    primal = greedy_after_contraction(rank, n)
    opposite = greedy_after_contraction(dual, n, reverse=True)
    assert primal[0] ^ opposite[0] == full
    for a in range(1, 1 << (n - 1)):
        b = full ^ a
        loss = rank[a] + rank[b] - rank[full]
        inside = primal[a] | primal[b]
        outside = opposite[a] | opposite[b]
        assert inside & ~primal[0] == 0
        assert outside & primal[0] == 0
        assert rank[full] - inside.bit_count() == loss
        assert n - (inside | outside).bit_count() == 2 * loss
        if loss < min(a.bit_count(), b.bit_count()):
            for side in (a, b):
                assert min(rank[side], dual[side]) < side.bit_count()


if __name__ == "__main__":
    for matrix in product(range(8), repeat=5):
        check(matrix)
    print("32,768 matrices x 15 nontrivial unordered splits passed")
