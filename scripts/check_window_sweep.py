"""Exhaustive comparison transcripts on four labels, using integer priorities.

Integrate the marked-cutoff length exactly, in units of half a score.
Check every compatible optimum, minimising over extensions per transcript.
"""
from itertools import permutations, combinations
from check_leakage_rate import binary


def check(r, supports, step):
    n = len(supports)
    orders = list(permutations(range(n)))
    pairs = list(combinations(range(n), 2))
    masks = range(1 << n)

    def greedy(order):
        s = 0
        for i in order:
            if r[s | (1 << i)] > r[s]:
                s |= 1 << i
        return s

    bases = {o: greedy(o) for o in orders}
    transcripts = {}
    for o in orders:
        for subset in range(1 << len(pairs)):
            edges = frozenset((i, j) if o.index(i) < o.index(j) else (j, i)
                              for k, (i, j) in enumerate(pairs) if subset >> k & 1)
            transcripts.setdefault(edges, set()).add(bases[o])

    checked = 0
    paid = 0
    for perm in orders:
        s = [supports[i] + step*perm[i] + 1 for i in range(n)]
        assert len(set(s)) == n
        sums = [sum(s[i] for i in range(n) if m >> i & 1) for m in masks]
        cost = sums[greedy(sorted(range(n), key=s.__getitem__))]
        marks = {}
        for x in range(n):
            for y in range(n):
                if s[x] >= s[y]:
                    continue
                a, b = max(supports[x], supports[y]), min(supports[x], supports[y])+step*n
                ends = sorted({a,b} | {s[i] for i in range(n) if i not in (x,y) and a < s[i] < b})
                good = []
                for l, u in zip(ends, ends[1:]):
                    m = sum(1 << i for i in range(n) if i not in (x,y) and s[i] <= l)
                    if r[m | 1<<x] + r[m | 1<<y] > r[m] + r[m | 1<<x | 1<<y]:
                        good.append((l,u))
                if not good:
                    continue
                lo, hi = good[0][0], good[-1][1]
                assert hi-lo == sum(u-l for l,u in good)
                # Centre t between the scores with both points closer to
                # t than either end of the pivotal interval.
                if lo < s[x] < s[y] < hi:
                    marks[y,x] = max(0, min(2*s[y], hi+s[x]) - max(2*s[x], lo+s[y]))
        for edges, possible in transcripts.items():
            bill = sum(marks.get(e,0) for e in edges)
            assert bill <= 2*(min(sums[m] for m in possible)-cost)
            checked += 1
            paid += bill > 0
    return checked, paid


if __name__ == '__main__':
    total = nonzero = 0
    for r in [binary(c) for c in ([1,1,2,2], [1,2,3,1], [1,2,4,7], [1,2,0,1])] + [
            [min(m.bit_count(),2) for m in range(16)]]:
        for offsets in ([0]*4, [0,4,8,12], [12,0,8,4]):
            a,b = check(r, offsets, 7)
            total += a
            nonzero += b
    print(total, 'transcript/score tests;', nonzero, 'positive charges')
