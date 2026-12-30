"""Check the cover decoder against all legal orders of small binary pairs."""
from itertools import permutations, combinations
from random import Random
from collections import Counter
from check_change_scan import rank_table, evaluate


def solve(o, W, M, N, P, stats):
    C = set(o) - W
    core = [x for x in o if x in W]
    m = len(core)
    # Indices stand for owner keys. Only extrema and owner equality
    # are needed outside the two grouped basis solvers.
    left = {x: max([0]+[i for i, w in enumerate(core, 1) if (w, x) in P]) for x in C}
    right = {x: min([m+1]+[i for i, w in enumerate(core, 1) if (x, w) in P]) for x in C}
    level = {}
    for x in sorted(C):  # IDs form a public topological order
        level[x] = max([0]+[level[y]+int(not any((y, w) in P and (w, x) in P
                                                for w in W))
                           for y in level if (y, x) in P])
    stats['layers', max(level.values(), default=0)+1] += 1
    tests = Counter()
    out = {}
    for j in range(max(level.values(), default=0)+1):
        def address(x):
            if x in W:
                return core.index(x)+1, 1, x
            return (left[x], 2, x) if level[x] < j else (right[x], 0, x)
        synthetic = sorted(o, key=address)
        assert all(synthetic.index(x) < synthetic.index(y) for x, y in P)
        B = [evaluate(synthetic, R) for R in (M, N)]
        if j == 0:
            out = {x: B[0][x]-B[1][x] for x in o}
        for x in C:
            if level[x] != j:
                continue
            prices = []
            for R, mask in zip((M, N), B):
                if mask[x]:
                    prices.append(right[x])
                else:
                    base = frozenset(y for y in o if mask[y])
                    support = [y for y in base if R((base-{y}) | {x}) == len(base)]
                    prices.append(max([left[x]]+[address(y)[0] for y in support]))
            a, b = prices
            if a == b:
                continue
            for z, sign in [(a, 1), (b, -1)]:
                if left[x] < z < right[x]:
                    w = core[z-1]
                    tests[w] += 1
                    if o.index(x) < o.index(w):
                        out[x] += sign
                        out[w] -= sign
    assert max(tests.values(), default=0) <= 2
    stats['max events', max(tests.values(), default=0)] += 1
    return out


def check(seed, stats, solver=solve):
    rng = Random(seed)
    E = range(6)
    M, N = [rank_table([rng.randrange(8) for _ in E]) for _ in range(2)]
    P = {p for p in combinations(E, 2) if rng.random() < .23}
    for z in E:
        P |= {(x, y) for x, y in combinations(E, 2) if (x, z) in P and (z, y) in P}
    def diff(S):
        return M(S) - N(S)
    answers = {o: evaluate(o, diff) for o in permutations(E)
               if all(o.index(x) < o.index(y) for x, y in P)}
    graph = set()
    for o, ans in answers.items():
        for i in range(len(E)-1):
            v = o[:i]+o[i:i+2][::-1]+o[i+2:]
            if v in answers and answers[v] != ans:
                graph.add(frozenset(o[i:i+2]))
    for w in E:
        near = {x for x in E if frozenset((w, x)) in graph}
        assert sum(not any(frozenset((x, y)) in graph for y in near)
                   for x in near) <= 2
    W = next(set(w) for k in range(7) for w in combinations(E, k)
             if all(set(w) & edge for edge in graph))
    for o, ans in answers.items():
        assert solver(o, W, M, N, P, stats) == ans
    return len(answers)


if __name__ == '__main__':
    counts = Counter()
    print(sum(check(seed, counts) for seed in range(150)), counts)
