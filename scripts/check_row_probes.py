"""Check row probes, hidden uniform blocks and the exact expected error."""
from fractions import Fraction
from itertools import permutations
from check_rank_list import bits, small_matroids, subsets


def partitions(mask):
    if not mask:
        yield ()
        return
    first = mask & -mask
    for sub in subsets(mask ^ first):
        for tail in partitions(mask ^ first ^ sub):
            yield (first | sub,) + tail


def check(rank, basis, order):
    before = {}
    prefix = won = 0
    for x in order:
        before[x] = prefix
        if rank[prefix | x] > rank[prefix]:
            won |= x
        prefix |= x

    def uniform(groups, keep_seen):
        for p in (*before.values(), prefix):
            sets = [g if keep_seen else g & ~p for g in groups]
            caps = [rank[p | g] - rank[p] for g in sets]
            for s in subsets(basis if keep_seen else basis & ~p):
                if rank[p | s] != rank[p] + sum(min((s & g).bit_count(), c)
                                                for g, c in zip(sets, caps)):
                    return False
        return True

    nominees = {}
    for b in bits(basis):
        x = next(y for y in order if rank[(basis ^ b) | y] == rank[basis])
        nominees[x] = nominees.get(x, 0) | b

    def stats(g):
        group = [x for x in order if x & g]
        actual = [int(bool(won & b)) for b in group]
        probe = []
        for b in group:
            base = before[b] | (basis ^ g)
            probe.append(int(rank[base | b] > rank[base]))
        assert all(i <= j for i, j in zip(probe, actual))
        lost = sum(actual) - sum(probe)
        s = len(group)
        holes = min(k - sum(actual[:k]) + sum(actual[k:]) for k in range(s+1))
        for t in range(1, s+2):
            step = (s+t-1)//t
            error = Fraction(0)
            for i in range(0, s, step):
                local = actual[i:i+step]
                answers = probe[i:i+step]
                error += Fraction(sum(x != y for x in local for y in answers), len(local))
            assert error <= 2*holes + lost + Fraction(s, t)
        return lost, holes, sum(actual)

    costs = {g: stats(g) for g in subsets(basis) if g}
    hidden = full = 0
    for groups in partitions(basis):
        if uniform(groups, False):
            hidden += 1
            for g in nominees.values():
                assert costs[g][:2] == (0, 0)
        if uniform(groups, True):
            full += 1
            for g in nominees.values():
                assert costs[g][:2] == (0, 0) and costs[g][2] <= 1
    return len(costs), hidden, full


if __name__ == '__main__':
    counts = [0, 0, 0, 0]
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for order in permutations(bits((1 << n) - 1)):
                        tests = (1,) + check(rank, basis, order)
                        counts = [u+v for u, v in zip(counts, tests)]
    print('instances, groups, unseen witnesses, full witnesses:', counts)
