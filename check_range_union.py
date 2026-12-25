"""Exhaust the two-chain graphic examples using ordinary forest greedy."""
from itertools import combinations


def forest(order, n):
    # p_i is i, q_i is -i and the closing edge is 0.
    component = list(range(n + 1))
    chosen = set()
    for e in order:
        x, y = (abs(e) - 1, abs(e)) if e else (0, n)
        a, b = component[x], component[y]
        if a != b:
            chosen.add(e)
            component = [a if c == b else c for c in component]
    assert len(chosen) == n
    return frozenset(chosen)


def check(m):
    n = 2 * m
    ground = set(range(-n, n + 1))
    a = {i for i in ground if i % 2}
    b = {i for i in ground if (i > 0 and i % 2) or (i < 0 and i % 2 == 0)}
    answers = set()
    for positions in combinations(range(2 * n), n):
        left = iter(range(1, n + 1))
        right = iter(range(-n, 0))
        seq = [next(left if i in positions else right) for i in range(2 * n)]
        for k in range(2 * n + 1):
            answers.add(forest(seq[:k] + [0] + seq[k:], n))

    def spread(s):
        counts = {len(g & s) for g in answers}
        return max(counts) - min(counts)

    assert [spread(s) for s in (a, b, a & b, a | b)] == [1, 1, m, m]
    for x in ground - {0}:
        assert any(x in g and not 0 in g and (g - {x}) | {0} in answers
                   for g in answers)
    print(f'm={m}: {len(answers)} bases, ranges 1 1 {m} {m}')


if __name__ == '__main__':
    for m in range(1, 5):
        check(m)
