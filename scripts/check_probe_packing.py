"""Enumerate every ordered pair of disjoint bases, anchor subset and reserve."""
from collections import Counter
from check_reservation_paths import families


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s-1) & mask


def check():
    stats = Counter()
    bits = [1 << i for i in range(6)]
    for bases in families():
        rank = [max((b & a).bit_count() for b in bases) for a in range(64)]
        g = max(bases, key=lambda b: [bool(i & b) for i in bits])
        for a in bases:
            x = 63 ^ a
            if x not in bases:
                continue
            for y in subsets(a):
                if not y:
                    continue
                stats['flags'] += 1
                z = a ^ y
                pref = [0]
                for i in bits:
                    if i & y:
                        pref.append(pref[-1] | i)
                m = len(pref)-1
                best = 0
                codes = set()
                for r in subsets(x):
                    stats['reserves'] += 1
                    def time(i, s):
                        return next((t for t, p in enumerate(pref) if
                                     rank[p | s | i] == rank[p | s]), m+1)
                    slots = sorted((time(i, r), i) for i in bits if i & x & ~r)
                    j = 0
                    cheap = 0
                    for t, i in slots:
                        q = z | pref[t-1] | j
                        if rank[q | i] > rank[q]:
                            assert t <= m
                            j |= i
                            if i < (pref[t] ^ pref[t-1]):
                                cheap |= i
                    assert cheap.bit_count() <= (g & x).bit_count()
                    assert (j ^ cheap).bit_count() <= (g & a).bit_count()
                    best = max(best, j.bit_count())
                    h = seen = 0
                    order = sorted((time(i, z | j), i) for i in bits if i & x & ~j)
                    for t, i in order:
                        q = pref[t] | seen
                        if rank[q | i] > rank[q]:
                            if r & i:
                                h |= i
                        else:
                            assert r & i
                        seen |= i & r
                    assert h.bit_count() <= 3-m+j.bit_count()
                    assert (j, h) not in codes
                    codes.add((j, h))
                    out = 0
                    for t, i in order:
                        q = pref[t] | out
                        if h & i or rank[q | i] == rank[q]:
                            out |= i
                    assert out == r
                assert best > 0, (a,x,y,bases)
                stats[m, best] += 1
    print(stats)


if __name__ == '__main__':
    check()
