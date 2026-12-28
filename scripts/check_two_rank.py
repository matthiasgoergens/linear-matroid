"""Check the two-rank compiler. Run python3 -B scripts/check_two_rank.py.

Sorted scans simulate the two solvers and the selections. The compiler
sees only the unweighted instances and the two unordered answers.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb
from random import Random

from check_boundary import greedy
from check_cyclic_split import subsets


def feasible(s, quotas):
    return all(len(s & f) <= q for f, q in quotas)


def solve(order, quotas):
    h = set()
    for x in order:
        if feasible(h | {x}, quotas):
            h.add(x)
    return frozenset(h)


def compile_blocks(e, rules, answers):
    predecessors = {x: set() for x in e}
    for quotas, h in zip(rules, answers):
        for y in e-h:
            for x in h:
                if feasible((h-{x}) | {y}, quotas):
                    predecessors[y].add(x)
    seen = set()
    canonical = []
    while seen != e:
        x = min(x for x in e-seen if predecessors[x] <= seen)
        seen.add(x)
        canonical.append(x)
    assert answers == tuple(solve(canonical, q) for q in rules)

    a, b = answers
    words = [[], []]
    left = right = 0
    for x in canonical:
        before = min(left, right)
        left += x in a
        right += x in b
        if (x in a) != (x in b):
            words[int(x in b)].append((x, min(left, right)-before))
    blocks = []
    for word in words:
        for i, (x, win) in enumerate(word):
            if i == 0 or (win and not word[i-1][1]):
                blocks.append((set(), set()))
            blocks[-1][win].add(x)
    return [(lost | won, len(won)) for lost, won in blocks]


def check(order, rules, optimum, stats):
    e = frozenset(order)
    answers = tuple(solve(order, q) for q in rules)
    a, b = answers
    blocks = compile_blocks(e, rules, answers)
    result = set(a & b)
    assert result <= optimum <= a | b
    remaining = [[x for x in order if x in exclusive] for exclusive in (a-b, b-a)]
    for block, count in blocks:
        tail = remaining[int(block <= b)]
        assert set(tail[:len(block)]) == block
        picked = set(tail[:count])
        del tail[:len(block)]
        assert picked == optimum & block
        result.update(picked)
    assert result == optimum
    stats['orders'] += 1
    stats['mixed blocks'] += sum(0 < count < len(block) for block, count in blocks)
    stats['more than two blocks'] += int(len(blocks) > 2)
    return answers


def binary_cover(cols):
    """Two-colour the crossing graph. Return None if it is not bipartite."""
    e = frozenset(range(len(cols)))
    r = {s: len(greedy(cols, (), s)) for s in subsets(e)}
    cyclic = [s for s in r if s and s != e
              and all(r[s | {x}] > r[s] for x in e-s)
              and all(r[s-{x}] == r[s] for x in s)]
    colors = {}
    for f in cyclic:
        if f in colors:
            continue
        colors[f] = 0
        stack = [f]
        while stack:
            x = stack.pop()
            for y in cyclic:
                if x & y and x-y and y-x:
                    if y not in colors:
                        colors[y] = 1-colors[x]
                        stack.append(y)
                    if colors[x] == colors[y]:
                        return None
    rules = [[(e, r[e])] for _ in range(2)]
    for f, color in colors.items():
        rules[color].append((f, r[f]))
    for s in r:
        assert r[s] == min(len(solve(sorted(s), q)) for q in rules)
    return rules


def products(factors):
    """Free product of binary diamonds (k=0) and selection gadgets (k>0)."""
    rules = [[], []]
    factors_data = []
    j = frozenset()
    before = 0
    for k in factors:
        n = 4*k+2 if k else 5
        items = tuple(range(len(j), len(j)+n))
        if k:
            # L, X, C have sizes k+1, 2k, k+1. The caps are nested.
            f, g = items[:k+1], items[:3*k+1]
            a, b, rank = 1, k+1, 2*k+1
        else:
            # Two triangles sharing one element.
            f, g = items[:3], items[2:]
            a, b, rank = 2, 2, 3
        rules[0].append((j.union(f), before+a))
        rules[1].append((j.union(g), before+b))
        factors_data.append((before, items, k))
        before += rank
        j = j.union(items)
        for q in rules:
            q.append((j, before))

    def r(s):
        value = 0
        for offset, items, k in factors_data:
            local = {i for i, x in enumerate(items) if x in s}
            if k:
                l = sum(x <= k for x in local)
                c = sum(x > 3*k for x in local)
                h = min(len(local), 1+len(local)-l, k+1+c, 2*k+1)
            else:
                h = len(greedy((2, 3, 1, 4, 5), (), local))
            value = min(value+len(local), offset+h)
        return value

    return len(j), rules, r


def reference(order, r):
    basis = set()
    for x in order:
        if r(basis | {x}) > len(basis):
            basis.add(x)
    return frozenset(basis)


if __name__ == '__main__':
    rng = Random(259)
    stats = Counter()
    for cols in [(2, 3, 1, 4, 5), (2, 3, 1, 4, 5, 0, 8)]:
        rules = binary_cover(cols)
        for order in permutations(range(len(cols))):
            check(order, rules, greedy(cols, (), order), stats)
    for _ in range(400):
        n = rng.randrange(2, 10)
        cols = [rng.randrange(1 << rng.randrange(6)) for _ in range(n)]
        rules = binary_cover(cols)
        if rules is None:
            continue
        stats['random binary instances'] += 1
        for _ in range(10):
            order = rng.sample(range(n), n)
            check(order, rules, greedy(cols, (), order), stats)
    print('binary', dict(stats))

    stats = Counter()
    for _ in range(300):
        factors = [0, rng.randrange(1, 5)] + [rng.randrange(4) for _ in range(rng.randrange(4))]
        rng.shuffle(factors)
        n, rules, r = products(factors)
        for order in (list(range(n)), rng.sample(range(n), n)):
            check(order, rules, reference(order, r), stats)
    print('mixed products', dict(stats))

    stats = Counter()
    for k in range(1, 7):
        n, rules, r = products([k])
        x = set(range(k+1, 3*k+1))
        pairs = set()
        outputs = set()
        for chosen in combinations(sorted(x), k):
            order = [*range(k+1), *chosen, *sorted(x-set(chosen)), *range(3*k+1, n)]
            optimum = reference(order, r)
            pairs.add(check(order, rules, optimum, stats))
            outputs.add(optimum)
        assert len(pairs) == 1 and len(outputs) == comb(2*k, k)
    n, rules, r = products([2]*6)
    order = [i for j in range(0, n, 10)
             for i in (*range(j, j+3), *range(j+6, j+2, -1), *range(j+7, j+10))]
    before = stats['mixed blocks']
    check(order, rules, reference(order, r), stats)
    # Six mixed blocks of signature 10 and five straddling joins in 01.
    assert stats['mixed blocks']-before == 11
    print('selection gadgets', dict(stats))
