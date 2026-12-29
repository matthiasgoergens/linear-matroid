"""Exhaust both directions of the release law and the cutoff algorithm."""
from itertools import permutations
from check_rank_list import bits, small_matroids, subsets
from check_row_probes import partitions


def check(r, b, order):
    p = 0
    cuts = [0]
    for x in order:
        p |= x
        cuts.append(p)
    before = dict(zip(order, cuts))

    def greedy(c):
        return sum(x for x in order if r[c | before[x] | x] > r[c | before[x]])

    free = {j: greedy(b ^ j) for j in subsets(b)}
    w = free[b]
    good = checks = 0
    for groups in partitions(b):
        split = all(r[p | s] == r[p] + sum(min((s & g).bit_count(), r[p | g]-r[p])
                                            for g in groups)
                    for p in cuts for s in subsets(b & ~p))
        law = sum(free[g].bit_count() for g in groups) == w.bit_count()
        for j, answer in free.items():
            predicted = 0
            for g in groups:
                available = [x for x in order if x & free[g] & ~(b ^ j)]
                predicted |= sum(available[:(g & j).bit_count()])
            law &= predicted == answer
            checks += 1
        assert law == split, (r, b, order, groups)
        if not split:
            continue
        good += 1
        for g in groups:
            # Test every cover of the assigned winners outside this group.
            forced = g | free[g]
            for extra in subsets(cuts[-1] & ~forced):
                work = [x for x in order if x & (forced | extra)]
                base = b ^ g
                while work:
                    i = len(work)//2
                    trial = base | sum(work[:i+1])
                    if r[trial] == r[b]:
                        work = work[:i]
                    else:
                        base = trial
                        work = work[i+1:]
                # base contains the strict prefix before the bottleneck.
                pivot = next(x for x in order if x & (forced | extra) and not x & base)
                assert (before[pivot] | pivot) & g == w & g
    return good, checks


if __name__ == '__main__':
    totals = [0, 0]
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for perm in permutations(bits((1 << n) - 1)):
                        counts = check(rank, basis, perm)
                        totals = [a+b for a, b in zip(totals, counts)]
    print('split witnesses, release checks:', totals)
