"""Executable version of the algorithm of SPLIT_CODE.md, written independently.

Binary matroids, labels 0..n-1, a hidden strict order. The only access to the
order is `Oracle.less`, which counts comparisons. Candidate transcripts are
enumerated exhaustively, so this runs only for small n. It checks, on every
run, that the answer equals greedy, that the true transcript is never dropped
and is halved at most once per label, that the total weight obeys the 3/4
decay, and that the simulator stays within the bound of the note.

    uv run python run_split_code.py
"""
from fractions import Fraction
from functools import lru_cache
from math import ceil, log2
import random
import sys


class Matroid:
    def __init__(self, cols):
        self.cols = list(cols)
        self.n = len(cols)
        self._rank = lru_cache(maxsize=None)(self._rank_uncached)

    def _rank_uncached(self, key):
        basis = []
        for a in key:
            v = self.cols[a]
            for b in basis:
                v = min(v, v ^ b)
            if v:
                basis.append(v)
                basis.sort(reverse=True)
        return len(basis)

    def rank(self, items):
        return self._rank(tuple(sorted(set(items))))

    @lru_cache(maxsize=None)
    def components(self, contracted, live):
        """Connected components of (M / contracted) | live, by minimum label."""
        con = list(contracted)
        base = self.rank(con)
        basis = []
        for x in live:
            if self.rank(con + basis + [x]) > base + len(basis):
                basis.append(x)
        parent = {x: x for x in live}

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        full = base + len(basis)
        for y in live:
            if y in basis:
                continue
            for x in basis:
                rest = [b for b in basis if b != x]
                if self.rank(con + rest + [y]) == full:
                    parent[find(x)] = find(y)
        groups = {}
        for x in live:
            groups.setdefault(find(x), []).append(x)
        return tuple(sorted((tuple(sorted(g)) for g in groups.values()), key=lambda g: g[0]))


class NeedAnswer(Exception):
    def __init__(self, request):
        self.request = request


def client(matroid, height, ask):
    """Run the client. `ask(x, d)` returns bit d of the word of x.
    Returns the list of (contracted, terminal set) pairs."""
    terminals = []

    def visit(contracted, live, depth):
        for comp in matroid.components(contracted, live):
            if depth == height or len(comp) <= height:
                terminals.append((contracted, comp))
                continue
            zero, one = [], []
            for x in comp:
                (one if ask(x, depth) else zero).append(x)
            if zero:
                visit(contracted, tuple(zero), depth + 1)
            if one:
                visit(tuple(sorted(contracted + tuple(zero))), tuple(one), depth + 1)

    visit((), tuple(range(matroid.n)), 0)
    return terminals


def word_bits(value, height):
    return tuple((value >> (height - 1 - i)) & 1 for i in range(height))


def enumerate_transcripts(matroid, height, forced):
    """All transcripts the client can produce when anchors have forced words."""
    done = []
    stack = [()]
    while stack:
        prefix = stack.pop()
        position = [0]
        requests = []

        def ask(x, d):
            if x in forced:
                return forced[x][d]
            i = position[0]
            if i == len(prefix):
                raise NeedAnswer((x, d))
            position[0] += 1
            requests.append((x, d))
            return prefix[i]

        try:
            client(matroid, height, ask)
        except NeedAnswer:
            stack.append(prefix + (0,))
            stack.append(prefix + (1,))
            continue
        words = {}
        for (x, d), bit in zip(requests, prefix):
            words[x] = words.get(x, ()) + (bit,)
        done.append((prefix, words))
    return done


class Oracle:
    def __init__(self, weight):
        self.weight = weight
        self.count = 0
        self.facts = []

    def less(self, a, b):
        self.count += 1
        result = self.weight[a] < self.weight[b]
        self.facts.append((a, b) if result else (b, a))
        return result

    def known_above(self):
        """For each label, the labels dearer than it by a chain of logged facts."""
        succ = {}
        for a, b in self.facts:
            succ.setdefault(a, set()).add(b)
        above = {}
        for start in list(succ):
            seen, stack = set(), [start]
            while stack:
                for nxt in succ.get(stack.pop(), ()):
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
            above[start] = seen
        return above


def merge_sort(items, oracle):
    if len(items) <= 1:
        return list(items)
    mid = len(items) // 2
    left, right = merge_sort(items[:mid], oracle), merge_sort(items[mid:], oracle)
    out, i, j = [], 0, 0
    while i < len(left) and j < len(right):
        if oracle.less(right[j], left[i]):
            out.append(right[j])
            j += 1
        else:
            out.append(left[i])
            i += 1
    return out + left[i:] + right[j:]


def is_prefix(a, b):
    return len(a) <= len(b) and b[: len(a)] == a


def solve(matroid, weight, sample, check=True):
    """The note takes k = n // ceil(log2(n+1)) anchors. Any k is sound, and
    the transcript count and simulator bound hold with H = ceil(log2(k+1)),
    so larger samples are used below to exercise deeper trees."""
    n = matroid.n
    k = len(sample)
    height = ceil(log2(k + 1))
    oracle = Oracle(weight)

    anchors = merge_sort(sorted(sample), oracle)
    cost_anchors = oracle.count
    forced = {a: word_bits(j + 1, height) for j, a in enumerate(anchors)}

    def at_least(x, j):
        """Is R(x) >= j, where R counts anchors at or before x?"""
        if j <= 0:
            return True
        if j > k:
            return False
        return not oracle.less(x, anchors[j - 1])

    candidates = enumerate_transcripts(matroid, height, forced)
    budget = 5 * n + n * ceil(log2(height + 1))
    weights = [Fraction(1)] * len(candidates)
    alive = list(range(len(candidates)))
    start_weight = Fraction(len(candidates))

    true_rank = {x: sum(1 for a in anchors if weight[a] <= weight[x]) for x in range(n)}
    true_word = {x: word_bits(true_rank[x], height) for x in range(n)}

    cache = dict(forced)
    answered = []
    uncached = [0]
    halved_labels = []

    def endpoint_mass(x, node, strict):
        total = Fraction(0)
        for c in alive:
            w = candidates[c][1].get(x, ())
            if is_prefix(node, w) and (len(w) > len(node) or not strict):
                total += weights[c]
        return total

    def ask(x, d):
        nonlocal alive
        v = cache.setdefault(x, ())
        if len(v) <= d:
            assert len(v) == d
            uncached[0] += 1
            total = sum(weights[c] for c in alive)
            assert endpoint_mass(x, v, True) == total
            u = v
            while endpoint_mass(x, u, True) * 2 > total:
                m0 = endpoint_mass(x, u + (0,), False)
                m1 = endpoint_mass(x, u + (1,), False)
                u = u + (1,) if m1 > m0 else u + (0,)
            q = u
            assert len(q) > len(v)
            assert endpoint_mass(x, q, False) * 4 > total
            pad = height - len(q)
            low = int("".join(map(str, q)) or "0", 2) << pad
            high = low + (1 << pad) - 1
            hit = at_least(x, low) and not at_least(x, high + 1)
            if hit:
                cache[x] = q
                keep = []
                for c in alive:
                    w = candidates[c][1].get(x, ())
                    if is_prefix(q, w) and len(w) > len(q):
                        keep.append(c)
                    elif is_prefix(w, q) and len(w) > len(v):
                        weights[c] /= 2
                        keep.append(c)
                        if c == true_index[0]:
                            halved_labels.append(x)
                alive = keep
            else:
                alive = [c for c in alive if not is_prefix(q, candidates[c][1].get(x, ()))]
                if len(q) > len(v) + 1 or True:
                    lo_v = int("".join(map(str, v)) or "0", 2) << (height - len(v))
                    mid = lo_v + (1 << (height - len(v) - 1))
                    cache[x] = v + ((1,) if at_least(x, mid) else (0,))
            assert sum(weights[c] for c in alive) * 4 <= total * 3
        bit = cache[x][d]
        if x not in forced:
            i = len(answered)
            answered.append(bit)
            alive = [c for c in alive if len(candidates[c][0]) > i and candidates[c][0][i] == bit]
        if check:
            assert bit == true_word[x][d]
            assert true_index[0] in alive
        return bit

    true_index = [None]
    if check:
        def truth(x, d):
            return true_word[x][d]

        recorded = []

        def recording(x, d):
            bit = truth(x, d)
            if x not in forced:
                recorded.append(bit)
            return bit

        client(matroid, height, recording)
        for c, (prefix, _) in enumerate(candidates):
            if prefix == tuple(recorded):
                true_index[0] = c
        assert true_index[0] is not None
        assert len(candidates) <= 2 ** budget

    before = oracle.count
    terminals = client(matroid, height, ask)
    cost_sim = oracle.count - before

    before = oracle.count
    winners = []
    for contracted, comp in terminals:
        order = merge_sort(list(comp), oracle)
        chosen = list(contracted)
        base = matroid.rank(chosen)
        for x in order:
            if matroid.rank(chosen + [x]) > base:
                chosen.append(x)
                base += 1
                winners.append(x)
    cost_sorts = oracle.count - before

    if check:
        chosen, greedy = [], []
        for x in sorted(range(n), key=lambda x: weight[x]):
            if matroid.rank(chosen + [x]) > len(chosen):
                chosen.append(x)
                greedy.append(x)
        assert sorted(winners) == sorted(greedy), "wrong basis"
        # The logged comparisons alone certify the answer, in the sense of
        # LinearMatroid/Certified.lean: a loser is spanned by labels known to
        # be cheaper, a winner is not spanned by all labels not known dearer.
        above = oracle.known_above()
        for x in range(n):
            if x in winners:
                rest = [y for y in range(n) if y != x and y not in above.get(x, ())]
                assert matroid.rank(rest + [x]) > matroid.rank(rest), "winner not certified"
            else:
                cheaper = [y for y in range(n) if x in above.get(y, ())]
                assert matroid.rank(cheaper + [x]) == matroid.rank(cheaper), "loser not certified"
        assert len(halved_labels) == len(set(halved_labels)), "halved twice on one label"
        final = sum(weights[c] for c in alive)
        assert final <= Fraction(3, 4) ** uncached[0] * start_weight
        bound = 3 * (n + log2(len(candidates))) / log2(4 / 3)
        assert cost_sim <= bound, (cost_sim, bound)

    return {
        "n": n, "k": k, "H": height, "candidates": len(candidates), "B": budget,
        "anchors": cost_anchors, "simulator": cost_sim, "sorts": cost_sorts,
        "total": oracle.count, "uncached": uncached[0], "requests": len(answered),
    }


def staircase(t, rng):
    cols = []
    for i in range(t):
        cols.append(1 << i)
        cols.append((1 << i) | rng.getrandbits(i) if i else 1)
    return cols


def dense(n, rk, rng):
    return [rng.getrandbits(rk) or 1 for _ in range(n)]


def graphic(vertices, edges):
    return [(1 << a) | (1 << b) for a, b in edges]


def exhaustive(name, cols, k):
    """Every order and every sample of size k."""
    from itertools import combinations, permutations
    matroid = Matroid(cols)
    n = matroid.n
    runs, worst = 0, 0
    for perm in permutations(range(n)):
        weight = {x: i for i, x in enumerate(perm)}
        for sample in combinations(range(n), k):
            r = solve(matroid, weight, list(sample))
            runs += 1
            worst = max(worst, r["simulator"])
    print(f"{name}: n={n} k={k} every order and sample, {runs} runs, "
          f"worst simulator comparisons {worst}")
    sys.stdout.flush()


def trials(name, cols, count, rng, k=None):
    matroid = Matroid(cols)
    n = matroid.n
    if k is None:
        k = n // ceil(log2(n + 1))
    rows = []
    for _ in range(count):
        perm = list(range(n))
        rng.shuffle(perm)
        weight = {x: i for i, x in enumerate(perm)}
        sample = rng.sample(range(n), k)
        rows.append(solve(matroid, weight, sample))
    mean = lambda key: sum(r[key] for r in rows) / len(rows)
    worst = lambda key: max(r[key] for r in rows)
    r = rows[0]
    print(f"{name}: n={n} k={r['k']} H={r['H']} runs={count} "
          f"candidates<= {worst('candidates')} (2^B with B={r['B']}) "
          f"requests mean {mean('requests'):.1f} uncached mean {mean('uncached'):.1f} "
          f"comparisons mean: anchors {mean('anchors'):.1f} simulator {mean('simulator'):.1f} "
          f"sorts {mean('sorts'):.1f} total {mean('total'):.1f} "
          f"(n log2 n = {n * log2(n):.0f})")
    sys.stdout.flush()


def main():
    rng = random.Random(1)
    k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    k5 = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    trials("K4", graphic(4, k4), 200, rng)
    trials("Fano", [1, 2, 3, 4, 5, 6, 7], 200, rng)
    trials("K5", graphic(5, k5), 100, rng)
    trials("staircase t=5", staircase(5, rng), 100, rng)
    trials("staircase t=6", staircase(6, rng), 60, rng)
    trials("dense 12 rank 6", dense(12, 6, rng), 60, rng)
    trials("dense 14 rank 7", dense(14, 7, rng), 30, rng)
    exhaustive("K4", graphic(4, k4), 2)
    exhaustive("Fano", [1, 2, 3, 4, 5, 6, 7], 2)
    trials("K4, deeper tree", graphic(4, k4), 200, rng, k=4)
    trials("Fano, deeper tree", [1, 2, 3, 4, 5, 6, 7], 200, rng, k=5)
    trials("K5, deeper tree", graphic(5, k5), 40, rng, k=5)
    trials("staircase t=5, deeper tree", staircase(5, rng), 40, rng, k=6)
    print("all assertions passed")


if __name__ == "__main__":
    main()
