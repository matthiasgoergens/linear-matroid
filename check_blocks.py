"""Brute-force check of the block selection lemma of BLOCK_SELECTION.md.

For a block S let tau(S) + 1 be the least nonempty trace of a circuit
on S and tau*(S) + 1 the least nonempty trace of a cocircuit. Claim:
the tau(S) lightest elements of S are in the minimum basis and the
tau*(S) heaviest are not. Also checks the dense set count used for
the structural move: after contracting X the survivors number
n - r + r(X) with rank r(X).
"""
import itertools
import random
import sys


def rank(cols):
    basis = []
    for c in cols:
        for b in basis:
            c = min(c, c ^ b)
        if c:
            basis.append(c)
    return len(basis)


def greedy(cols, order):
    basis, win = [], set()
    for i in order:
        c = cols[i]
        for b in basis:
            c = min(c, c ^ b)
        if c:
            basis.append(c)
            win.add(i)
    return win


def minimal(sets):
    sets = sorted(sets, key=len)
    out = []
    for s in sets:
        if not any(t <= s for t in out):
            out.append(s)
    return out


def main(seed, trials):
    rng = random.Random(seed)
    blocks = decided = 0
    for _ in range(trials):
        n = rng.randint(4, 9)
        k = rng.randint(1, n - 1)
        cols = [rng.randrange(1, 2 ** k) for _ in range(n)]
        r = rank(cols)
        ground = frozenset(range(n))
        subsets = [frozenset(s) for m in range(1, n + 1)
                   for s in itertools.combinations(range(n), m)]
        circuits = minimal([s for s in subsets
                            if rank([cols[i] for i in s]) < len(s)])
        cocircuits = minimal([s for s in subsets
                              if rank([cols[i] for i in ground - s]) < r])
        order = list(range(n))
        rng.shuffle(order)
        pos = {e: p for p, e in enumerate(order)}
        win = greedy(cols, order)
        assert len(win) == r
        for _ in range(12):
            S = frozenset(rng.sample(range(n), rng.randint(1, n)))
            tr = [len(c & S) for c in circuits if c & S]
            ctr = [len(c & S) for c in cocircuits if c & S]
            tau = min(tr) - 1 if tr else len(S)
            ctau = min(ctr) - 1 if ctr else len(S)
            by_weight = sorted(S, key=pos.get)
            assert all(e in win for e in by_weight[:tau])
            assert all(e not in win for e in by_weight[len(S) - ctau:])
            blocks += 1
            decided += tau + ctau
            # contraction of X = S: survivors and their rank
            rx = rank([cols[i] for i in S])
            rest = [e for e in order if e not in S]
            span = [cols[i] for i in S]
            low = set()
            for e in rest:
                if rank(span + [cols[e]]) > rank(span):
                    span.append(cols[e])
                    low.add(e)
            assert low <= win
            assert len(low) == r - rx
    print(f"seed {seed}: {trials} matroids, {blocks} blocks, "
          f"{decided} certified decisions, all claims held")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1,
         int(sys.argv[2]) if len(sys.argv) > 2 else 400)
