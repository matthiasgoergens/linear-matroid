"""Exhaust common samples on four columns. Ranks stand in for key comparisons."""
from itertools import product


def screen(rows, sample, k):
    ell = k.bit_length()
    q = (k+ell-1)//ell
    out = set()
    thresholds = []
    heavy = 0
    probes = 0
    for i, (xs,y) in enumerate(rows):
        a = sorted(xs & sample)[:q*ell]
        for r in range(q, q*ell+1, q):
            if r > len(a):
                out.update((x,i) for x in xs)
                thresholds.append(None)
                break
            probes += 1
            if a[r-1] >= y:
                thresholds.append(a[r-1])
                break
        else:
            heavy += 1
            thresholds.append(y)
    wide = 0
    for x in set.union(*(xs for xs,_ in rows)):
        a = sorted(((t,i) for i,t in enumerate(thresholds)
                    if t is not None and x in rows[i][0]), reverse=True)
        for r in range(k, k*ell+1, k):
            if r > len(a) or a[r-1][0] <= x:
                out.update((x,i) for _,i in a[:r])
                break
        else:
            wide += 1
            out.update((x,i) for t,i in a if t > x)
    hits = {(x,i) for i,(xs,y) in enumerate(rows) for x in xs if x < y}
    assert hits <= out
    return len(out-hits), probes, heavy, wide


def check(rows, n, k):
    ell = k.bit_length()
    w = sum(x < y for xs,y in rows for x in xs)
    sums = [0]*4
    for mask in range(1 << n):
        sample = {x for x in range(n) if mask >> x & 1}
        weight = (ell-1)**(n-len(sample))
        for i,z in enumerate(screen(rows,sample,k)):
            sums[i] += weight*z
    mass = ell**n
    assert sums[0] <= 3*n*k*mass
    assert sums[1]*k <= (n*k+w)*mass
    assert sums[2]*ell*k <= w*mass
    assert sums[3]*ell*k <= (w+2*n*k)*mass
    return sums[2] > 0, sums[3] > 0


if __name__ == "__main__":
    counts = [0,0]
    for k in (2,3,4):
        for cuts in product(range(5), repeat=4):
            for omit in (False, True):
                rows = [(set(range(4)) - ({i} if omit else set()), y)
                        for i,y in enumerate(cuts)]
                for i,flag in enumerate(check(rows,4,k)):
                    counts[i] += flag
    assert min(counts) > 0
    print("60000 screens passed; cases exercising each overflow:", counts)
