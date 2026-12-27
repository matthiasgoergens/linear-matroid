"""Pivot quicksort on a binary matroid with free reductions, to test item 3
of FRESH_EYES.md section 14.

    nice uv run --no-project python explore_cell_peel.py [n ...]

solve(cell): drop loops, take coloops, and in every parallel class keep only
the cheapest label (size - 1 comparisons).  If labels remain, compare all of
them with a random pivot, solve the lower part, contract it, solve the upper
part.  Every step is sound, and the answer is asserted against greedy.
Reported: comparisons per label, split into pivot and parallel comparisons.
"""
import random
import sys

from explore_sample_basis import families, greedy

sys.setrecursionlimit(100000)
HYBRID = __import__("os").environ.get("HYBRID", "") == "1"


class Rref:
    def __init__(self):
        self.rows = {}

    def reduce(self, v):
        for p, r in self.rows.items():
            if v >> p & 1:
                v ^= r
        return v

    def insert(self, v):
        v = self.reduce(v)
        if not v:
            return False
        p = v.bit_length() - 1
        for q in list(self.rows):
            if self.rows[q] >> p & 1:
                self.rows[q] ^= v
        self.rows[p] = v
        return True


def coloops(vecs):
    """Labels of a loop-free cell that lie in no circuit."""
    rows = {}  # pivot -> (vector, mask of basis indices)
    basis = []
    used = 0
    for e, v in vecs.items():
        m = 0
        for p in sorted(rows, reverse=True):
            if v >> p & 1:
                v ^= rows[p][0]
                m ^= rows[p][1]
        if v:
            rows[v.bit_length() - 1] = (v, m | 1 << len(basis))
            basis.append(e)
        else:
            used |= m
    return [b for i, b in enumerate(basis) if not used >> i & 1]


def solve(vecs, rank, rng, stats, winners):
    vecs = {e: v for e, v in vecs.items() if v}
    while True:
        cl = coloops(vecs)
        for e in cl:
            winners.add(e)
            del vecs[e]
        classes = {}
        for e, v in vecs.items():
            classes.setdefault(v, []).append(e)
        changed = False
        for v, es in classes.items():
            if len(es) > 1:
                stats["parallel"] += len(es) - 1
                keep = min(es, key=rank.get)
                for e in es:
                    if e != keep:
                        del vecs[e]
                changed = True
        if not changed:
            break
    if not vecs:
        return
    if HYBRID and len(vecs) >= 8:
        # one round of short circuits and cocircuits, charged one comparison
        # per label (set maxima); keep going while it settles a quarter
        from explore_circuit_rounds import round_sets
        from explore_sample_basis import project
        stats["circuit"] += len(vecs)
        circs, cocircs = round_sets(vecs, rng)
        lose = {max(c, key=rank.get) for c in circs.values()}
        win = {min(d, key=rank.get) for d in cocircs.values()}
        winners |= win
        rest = {e: v for e, v in vecs.items() if e not in lose and e not in win}
        if win:
            rest = project(rest, [vecs[e] for e in win])
        if 4 * (len(lose) + len(win)) >= len(vecs):
            solve(rest, rank, rng, stats, winners)
            return
        vecs = {e: v for e, v in rest.items() if v}
        if not vecs:
            return
    items = list(vecs)
    p = rng.choice(items)
    stats["pivot"] += len(items) - 1
    low = {e: vecs[e] for e in items if rank[e] <= rank[p]}
    high = {e: vecs[e] for e in items if rank[e] > rank[p]}
    solve(low, rank, rng, stats, winners)
    r = Rref()
    for v in low.values():
        r.insert(v)
    solve({e: r.reduce(v) for e, v in high.items()}, rank, rng, stats, winners)


def chains(n, rng):
    half = n // 2
    for name, dense in (("dyadic chain, canonical tight order", False),
                        ("random-prefix chain, canonical tight order", True)):
        vecs, order = {}, []
        for i in range(half):
            vecs[2 * i] = 1 << i
            y = 1 << i
            if dense:
                y |= rng.getrandbits(i) if i else 0
            else:
                j = 1
                while i - (1 << j) + 1 >= 0:
                    y |= 1 << (i - (1 << j) + 1)
                    j += 1
            vecs[2 * i + 1] = y
            order += [2 * i, 2 * i + 1]
        yield name, vecs, order


def main():
    sizes = [int(a) for a in sys.argv[1:]] or [128, 512]
    for n in sizes:
        print("n = %d" % n)
        fams = list(families(n, random.Random(1000 + n))) + list(chains(n, random.Random(n)))
        for name, vecs, order in fams:
            rank = {e: i for i, e in enumerate(order)}
            rng = random.Random(9)
            stats = {"pivot": 0, "parallel": 0, "circuit": 0}
            winners = set()
            shuffled = list(vecs.items())
            rng.shuffle(shuffled)
            solve(dict(shuffled), rank, rng, stats, winners)
            assert winners == set(greedy(vecs, rank)), name
            print("  %-44s pivot %.2f  parallel %.2f  circuit %.2f  total %.2f per label"
                  % (name, stats["pivot"] / n, stats["parallel"] / n, stats["circuit"] / n,
                     sum(stats.values()) / n), flush=True)


if __name__ == "__main__":
    main()
