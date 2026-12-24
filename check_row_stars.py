"""Exact one-endpoint checks, including two families of binary tries."""
from itertools import permutations, product

from check_boundary import greedy


def check(q, outsiders, order, tree=None):
    rows = range(q)
    cols = [1 << i for i in rows] + list(outsiders)
    fixed = [{i for i in rows if not (s >> i & 1)} for s in range(1 << q)]
    f = [greedy(cols, c, order) for c in fixed]
    stars = {x: 0 for x in f[-1]}
    for i in rows:
        for j in rows:
            for x in f[(1 << i) | (1 << j)]:
                stars[x] |= 1 << i
    if tree is not None:
        assert stars == dict(enumerate(tree, q))
    for s, c in enumerate(fixed):
        basis = c | f[s]
        out = f[s] | {next(x for x in order if greedy(cols, basis - {i}, [x]))
                      for i in c}
        hits = {x for x, mask in stars.items() if mask & s}
        assert hits <= out <= f[-1]
        if tree is not None:
            assert hits | {q} == out
    return stars


def example(q, balanced):
    full = (1 << q) - 1
    columns, witnesses = [full], [full]

    def visit(lo, hi):
        if hi - lo <= 1:
            return
        mid = (lo + hi) // 2 if balanced else hi - 1
        columns.append((1 << hi) - (1 << mid))
        witnesses.append((1 << hi) - (1 << lo))
        visit(lo, mid)
        visit(mid, hi)

    visit(0, q)
    order = list(range(q, 2*q)) + list(range(q))
    stars = check(q, columns, order, witnesses)
    if balanced:
        for t in range(q.bit_length()):
            assert sum(min(2**t, bin(m).count("1")) for m in stars.values()) == q*(1+t)


if __name__ == "__main__":
    count = 0
    for q in range(1, 4):
        for outsiders in product(range(1 << q), repeat=2):
            for order in permutations(range(q+2)):
                check(q, outsiders, order)
                count += 1
    print(count, "ordered binary instances, every release set")
    for q in [1, 2, 4, 8]:
        for balanced in [True, False]:
            example(q, balanced)
    print("Balanced and comb trees through eight leaves, every release set")
