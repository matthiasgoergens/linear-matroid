"""Halving over candidate optima against an adaptive adversary.

The adversary answers each comparison with the outcome that refutes fewer
alive bases (ties: random). Any such answer sequence is consistent with a
strict order because only incomparable pairs are asked.
"""
import itertools
import random
import sys
from math import log2

sys.path.insert(0, "/Users/matthias/prog/linear-matroid/.claude/worktrees/wild-labels")
import run_split_code as s


class Rank:
    """Matroid from an arbitrary rank function on frozensets (for non-binary)."""
    def __init__(self, n, fn):
        self.n = n
        self.fn = fn

    def rank(self, items):
        return self.fn(frozenset(items))


def bases_of(m):
    n = m.n
    r = m.rank(range(n))
    return [frozenset(c) for c in itertools.combinations(range(n), r) if m.rank(c) == r]


def prepare(m):
    n = m.n
    bases = bases_of(m)
    index = {b: i for i, b in enumerate(bases)}
    exch = [[(x, y) for x in b for y in range(n)
             if y not in b and (b - {x}) | {y} in index] for b in bases]
    return bases, exch


def run(n, bases, exch, rng, mode):
    alive = list(range(len(bases)))
    less = [[False] * n for _ in range(n)]
    steps = 0
    min_frac = 1.0
    trace = []
    while len(alive) > 1:
        kill = {}
        for g in alive:
            for (x, y) in exch[g]:
                kill[(y, x)] = kill.get((y, x), 0) + 1
        best, pair, tot = -1, None, 0
        for (y, x), c1 in kill.items():
            if less[y][x] or less[x][y]:
                continue
            c2 = kill.get((x, y), 0)
            v = min(c1, c2)
            if v > best or (v == best and c1 + c2 > tot):
                best, pair, tot = v, (y, x), c1 + c2
        if pair is None:
            return steps, min_frac, len(alive), trace
        y, x = pair
        c1 = kill.get((y, x), 0)   # outcome y<x
        c2 = kill.get((x, y), 0)   # outcome x<y
        steps += 1
        min_frac = min(min_frac, best / len(alive))
        trace.append((len(alive), best))
        if mode == "adversary":
            first = c1 < c2 or (c1 == c2 and rng.random() < 0.5)
        else:
            first = rng.random() < 0.5
        lo, hi = (y, x) if first else (x, y)
        below = [i for i in range(n) if less[i][lo]] + [lo]
        above = [j for j in range(n) if less[hi][j]] + [hi]
        for i in below:
            for j in above:
                less[i][j] = True
        alive = [g for g in alive if not any(less[b][a] for (a, b) in exch[g])]
    return steps, min_frac, len(alive), trace


def study(name, m, rng, reps=5):
    n = m.n
    bases, exch = prepare(m)
    res = [run(n, bases, exch, rng, "adversary") for _ in range(reps)]
    steps = [r[0] for r in res]
    r = m.rank(range(n))
    print(f"{name}: n={n} rank={r} bases={len(bases)} (log2 {log2(len(bases)):.1f}) "
          f"adversary comparisons max {max(steps)} = {max(steps)/n:.2f} n; "
          f"min kill fraction {min(x[1] for x in res):.4f}; "
          f"unresolved {sum(1 for x in res if x[2] != 1)}")
    sys.stdout.flush()


def uniform(n, r):
    return Rank(n, lambda a: min(len(a), r))


def partition(blocks, caps):
    owner = {}
    for i, b in enumerate(blocks):
        for x in b:
            owner[x] = i
    n = len(owner)
    return Rank(n, lambda a: sum(min(c, sum(1 for x in a if owner[x] == i))
                                 for i, c in enumerate(caps)))


rng = random.Random(4)
k5 = [(a, b) for a in range(5) for b in range(a + 1, 5)]
k6 = [(a, b) for a in range(6) for b in range(a + 1, 6)]
for n in (6, 10, 14):
    study(f"U(1,{n})", uniform(n, 1), rng)
for n, r in ((8, 4), (10, 5), (12, 6), (14, 7)):
    study(f"U({r},{n})", uniform(n, r), rng, reps=3)
study("pairs x6", partition([[2 * i, 2 * i + 1] for i in range(6)], [1] * 6), rng)
study("triples x4", partition([[3 * i, 3 * i + 1, 3 * i + 2] for i in range(4)], [1] * 4), rng)
study("K5", s.Matroid(s.graphic(5, k5)), rng)
study("K6", s.Matroid(s.graphic(6, k6)), rng, reps=3)
for t in (4, 5, 6, 7, 8):
    study(f"staircase {t}", s.Matroid(s.staircase(t, rng)), rng, reps=3)
for n, r in ((10, 5), (12, 6), (14, 7)):
    study(f"dense {n}/{r}", s.Matroid(s.dense(n, r, rng)), rng, reps=3)
