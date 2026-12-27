"""Nomination from the optimum of a random sample.  Run:

    nice uv run --no-project python explore_sample_basis.py [n ...]

Question (SHORT_GAPS.md, statement A): can a basis that is adapted to many
levels of the hidden chain be found cheaply?  Candidate tested here: sample
the labels at rate p, solve the restriction recursively, extend its optimum
F to a basis B of the whole matroid, and run one nomination pass on B
(minimum of every fundamental cocircuit wins, maximum of every fundamental
circuit loses).  Sample labels outside F are losers and are deleted first.
Certified winners are contracted, certified losers deleted, and the rest is
solved recursively.

Reported: `resid` = fraction of the top-level call left for the second
recursive call, and `work/n` = total size of all nomination passes in the
whole recursion divided by n (each pass is one set-minima and one
set-maxima call, expected linear in its size, so work is a proxy for
comparisons up to a constant).  `base` is the same recursion with a random
basis instead of the sample optimum (p = 0), for comparison.

Binary matroids only; every certification is checked against greedy.
"""
import math
import random
import sys

sys.setrecursionlimit(100000)
ROUNDS = int(__import__("os").environ.get("ROUNDS", "1"))


class Ech:
    """Echelon form over GF(2) with the combination of inserted vectors."""

    def __init__(self):
        self.rows = {}  # leading bit -> (vector, combination mask)
        self.count = 0

    def reduce(self, v):
        combo = 0
        rows = self.rows
        while v:
            p = v.bit_length() - 1
            row = rows.get(p)
            if row is None:
                break
            v ^= row[0]
            combo ^= row[1]
        return v, combo

    def insert(self, v):
        """Insert if independent; return the index given to it, or None."""
        v, combo = self.reduce(v)
        if not v:
            return None
        idx = self.count
        self.rows[v.bit_length() - 1] = (v, combo | (1 << idx))
        self.count += 1
        return idx


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def greedy(vecs, rank):
    ech = Ech()
    out = set()
    for e in sorted(vecs, key=rank.__getitem__):
        if ech.insert(vecs[e]) is not None:
            out.add(e)
    return out


def project(vecs, contracted):
    """Columns of the contraction by the given independent vectors."""
    ech = Ech()
    for v in contracted:
        ech.insert(v)
    pivots = sorted(ech.rows, reverse=True)
    rows = ech.rows
    out = {}
    for e, v in vecs.items():
        for p in pivots:
            if (v >> p) & 1:
                v ^= rows[p][0]
        out[e] = v
    return out


class Stats:
    def __init__(self):
        self.work = 0
        self.top_resid = None
        self.calls = 0


def solve(vecs, rank, p, rng, stats, depth=0, truth=None):
    vecs = {e: v for e, v in vecs.items() if v}  # drop loops
    n = len(vecs)
    if n == 0:
        return set()
    if n <= 8:
        stats.work += n * max(1, math.ceil(math.log2(n)))
        return greedy(vecs, rank)
    stats.calls += 1
    elems = list(vecs)
    sample = [e for e in elems if rng.random() < p]
    in_sample = set(sample)
    if sample:
        f = solve({e: vecs[e] for e in sample}, rank, p, rng, stats, depth + 1)
    else:
        f = set()
    dead = in_sample - f  # losers of a restriction are losers
    first = [e for e in elems if e in f]
    rest = [e for e in elems if e not in in_sample]
    rng.shuffle(rest)
    cur = {e: vecs[e] for e in first + rest}
    pref = first + rest
    all_winners = set()
    for _ in range(ROUNDS):
        winners, losers, basis, outside = nominate(cur, rank, pref, stats)
        if truth is not None:
            assert winners <= truth and not (losers & truth) and not (dead & truth)
        all_winners |= winners
        keep = [e for e in basis + outside if e not in winners and e not in losers]
        cur = project({e: cur[e] for e in keep}, [cur[w] for w in winners])
        cur = {e: v for e, v in cur.items() if v}
        pref = [e for e in keep if e in cur]  # surviving basis labels first
        if not winners and not losers:
            break
    if depth == 0:
        stats.top_resid = len(cur) / n
    return all_winners | solve(cur, rank, p, rng, stats, depth + 1)


def nominate(vecs, rank, pref, stats):
    """One pass on the basis built greedily along `pref`: the lightest label of
    every fundamental cocircuit wins, the heaviest of every circuit loses."""
    ech = Ech()
    basis = []
    outside = []
    for e in pref:
        if ech.insert(vecs[e]) is not None:
            basis.append(e)
        else:
            outside.append(e)
    stats.work += len(basis) + len(outside)
    cut_min = list(basis)
    losers = set()
    for y in outside:
        _, combo = ech.reduce(vecs[y])
        top = y
        ry = rank[y]
        for i in bits(combo):
            b = basis[i]
            if rank[b] > rank[top]:
                top = b
            if ry < rank[cut_min[i]]:
                cut_min[i] = y
        losers.add(top)
    winners = set(cut_min)
    assert not (winners & losers)
    return winners, losers, basis, outside


# ---------------------------------------------------------------- families
def tighten(vecs, order):
    """Keep the order of the optimum; put each outsider just behind its partner."""
    rank = {e: i for i, e in enumerate(order)}
    ech = Ech()
    basis = []
    behind = {}
    loops = []
    for e in order:
        if ech.insert(vecs[e]) is not None:
            basis.append(e)
            behind[e] = []
        else:
            _, combo = ech.reduce(vecs[e])
            if combo == 0:
                loops.append(e)
            else:
                partner = max((basis[i] for i in bits(combo)), key=rank.__getitem__)
                behind[partner].append(e)
    out = []
    for b in basis:
        out.append(b)
        out.extend(behind[b])
    return out + loops


def random_binary(n, rng, weight=None, band=None):
    r = n // 2
    vecs = {}
    for e in range(n):
        if weight is None:
            v = rng.getrandbits(r)
        else:
            if band is None:
                rows = rng.sample(range(r), weight)
            else:
                lo = min(r - band, max(0, e * r // n - band // 2))
                rows = rng.sample(range(lo, lo + band), weight)
            v = sum(1 << i for i in rows)
        vecs[e] = v
    return vecs


def reed_muller(m):
    r = (m - 1) // 2
    monos = [s for s in range(1 << m) if bin(s).count("1") <= r]
    vecs = {}
    for x in range(1 << m):
        v = 0
        for i, s in enumerate(monos):
            if s & x == s:
                v |= 1 << i
        vecs[x] = v
    return vecs


def hyperplane_tree(m, rng):
    def rec(points):
        if len(points) <= 1:
            return list(points)
        while True:
            a = rng.randrange(1, 1 << m)
            c = rng.randrange(2)
            first = [x for x in points if bin(a & x).count("1") % 2 == c]
            if 0 < len(first) < len(points):
                break
        chosen = set(first)
        return rec(first) + rec([x for x in points if x not in chosen])

    return rec(list(range(1 << m)))


def families(n, rng):
    def shuffled(vecs):
        order = list(vecs)
        rng.shuffle(order)
        return order

    v = random_binary(n, rng)
    yield "random binary, random order", v, shuffled(v)
    yield "random binary, tightened", v, tighten(v, shuffled(v))
    v = random_binary(n, rng, weight=3)
    yield "weight 3, tightened", v, tighten(v, shuffled(v))
    v = random_binary(n, rng, weight=3, band=32)
    yield "weight 3 band 32, tightened", v, tighten(v, shuffled(v))
    v = random_binary(n, rng, weight=2)
    yield "weight 2 (graph), tightened", v, tighten(v, shuffled(v))
    m = round(math.log2(n))
    if (1 << m) == n and m % 2 == 1:
        v = reed_muller(m)
        yield "Reed-Muller, hyperplane tree", v, hyperplane_tree(m, rng)
        yield "Reed-Muller, random order", v, shuffled(v)


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [128, 512]
    rates = [float(x) for x in __import__('os').environ.get('RATES', '0,0.5,0.75').split(',')]
    for n in sizes:
        print(f"n = {n}")
        print(f"  {'family':34s}" + "".join(f"  p={p:<4} resid work/n" for p in rates))
        only = __import__("os").environ.get("FAMILY", "")
        for name, vecs, order in families(n, random.Random(1000 + n)):
            if only not in name:
                continue
            rank = {e: i for i, e in enumerate(order)}
            truth = greedy(vecs, rank)
            line = f"  {name:34s}"
            for p in rates:
                stats = Stats()
                got = solve(vecs, rank, p, random.Random(7), stats, truth=truth)
                assert got == truth, (name, p)
                line += f"        {stats.top_resid:5.2f} {stats.work / n:6.1f}"
            print(line)
            sys.stdout.flush()


if __name__ == "__main__":
    main()
