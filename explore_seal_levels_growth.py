"""Check of the refined bill for the first phase of the price search
(SEAL_LEVELS.md, Section 2).

Change against PRICE_CHAIN.md Section 1: sweep with threshold
total/(F K) instead of total/F, still boosting by F on a miss.  Then

  * there are fewer than F K marks, so at most 2 ceil(log2(F K)) + 2
    comparisons per arrival in this implementation,
  * the total mass grows by a factor below 1 + 1/K per arrival,
  * the true record keeps mass at least F^D prod Cat(final gaps),

and therefore   b D <= log2 L + arrivals log2(1 + 1/K) + gap bill,
gap bill = log2(Cat(n) / prod Cat(final gaps))
        <= 3|C| + 1 + 1.5 (|C|+1) log2((n+1)/(|C|+1)).
The menus are those of check_price_chain.py, imported unchanged.
"""
from bisect import bisect_right
from fractions import Fraction
from math import comb, log2, ceil
from random import Random

from check_batch_repair import vamos
from check_boundary import greedy
from check_price_chain import menu


def phase_one(order, prices, arrival, b, K):
    n, F = len(order), 2**b
    L = sorted({p for p, _ in prices.values()})
    truth, _ = prices[order]
    pos = {x: j for j, x in enumerate(order, 1)}
    cat = [comb(2*i, i)//(i+1) for i in range(n+1)]
    C, calls, d = [], 0, 0
    records = {(p, ()): cat[n] for p in L}
    start = sum(records.values())
    for step, x in enumerate(arrival, 1):
        pre = tuple(pos[c] for c in C)
        W = sum(records.values())
        hist = [0]*(len(C)+1)
        for (p, ranks), w in records.items():
            hist[bisect_right(ranks, p[x])] += w
        marks, mass = [], 0
        for i, w in enumerate(hist):
            mass += w
            if F*K*mass > W:
                marks.append(i)
                mass = 0
        assert len(marks) < F*K
        lo, hi, used = -1, len(marks), 0
        while hi-lo > 1:
            z = (lo+hi)//2
            i = marks[z]
            if i:
                used += 1
            if i and pos[x] < pos[C[i-1]]:
                hi = z
                continue
            if i < len(C):
                used += 1
            if i < len(C) and pos[C[i]] < pos[x]:
                lo = z
            else:
                lo = hi = z
        assert used <= 2*ceil(log2(F*K)) + 2
        calls += used
        if lo == hi:
            i = marks[lo]
            new = {}
            for (p, ranks), w in records.items():
                ends = (0,)+ranks+(n+1,)
                g = ends[i+1]-ends[i]-1
                for r in range(ends[i]+1, ends[i+1]):
                    copies = cat[r-ends[i]-1]*cat[ends[i+1]-r-1]
                    new[p, ranks[:i]+(r,)+ranks[i:]] = w//cat[g]*copies
            assert sum(new.values()) <= W
            records = new
            C.insert(i, x)
        else:
            left = marks[lo] if lo >= 0 else -1
            right = marks[hi] if hi < len(marks) else len(C)+1
            for p, ranks in records:
                if left < bisect_right(ranks, p[x]) < right:
                    records[p, ranks] *= F
            if bisect_right(pre, truth[x]) == bisect_right(pre, pos[x]):
                d += 1
        # growth below 1 + 1/K per arrival, exactly
        assert sum(records.values())*K <= W*(K+1)
        assert sum(records.values())*K**step <= start*(K+1)**step
    actual = tuple(pos[c] for c in C)
    ends = (0,)+actual+(n+1,)
    gaps = [ends[i+1]-ends[i]-1 for i in range(len(C)+1)]
    shapes = 1
    for g in gaps:
        shapes *= cat[g]
    assert records[truth, actual] >= F**d*shapes
    # exact form of the refined bill
    assert Fraction(F**d*shapes) <= Fraction(len(L)*cat[n]*(K+1)**n, K**n)
    bill = log2(cat[n]/shapes)
    c = len(C)
    bound = 3*c + 1 + 1.5*(c+1)*log2((n+1)/(c+1))
    assert bill <= bound + 1e-9
    assert b*d <= log2(len(L)) + n*log2(1+1/K) + bill + 1e-9
    return d, c, bill, bound, calls


if __name__ == '__main__':
    rng = Random(4117)
    for columns, n in [([1, 1, 2, 3, 0], 5), ([1, 2, 4, 3, 5, 7], 6), (None, 8)]:
        rank = vamos if columns is None else lambda s: len(greedy(columns, (), s))
        table = menu(n, rank)
        cases = rng.sample(list(table), min(60, len(table)))
        out = [phase_one(order, table, rng.sample(range(n), n), b, K)
               for order in cases for b in (1, 2) for K in (1, 2, 4, 16)]
        print(n, 'labels,', len(out), 'searches; runs with D>0:', sum(o[0] > 0 for o in out),
              '; mean chain length', round(sum(o[1] for o in out)/len(out), 2),
              '; largest gap bill / bound', round(max(o[2]/o[3] for o in out), 3))
    # The two Catalan inequalities behind the bound, for g below 40.
    cat = [comb(2*i, i)//(i+1) for i in range(40)]
    for g in range(40):
        assert 2*cat[g]*(g+1)**1.5 >= 4**g and cat[g] <= 4**g
    print('refined bill verified')
