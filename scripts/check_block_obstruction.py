"""Check grid clocks, the forbidden child and the survival count."""
from itertools import product
from random import Random


def grid(B, h):
    d = 2*B
    N = d**h
    rows, levels, arcs = [], [], []
    for i in range(h):
        width = d**(h-i)
        step = width//B
        levels.append(step)
        for base in range(0, N, width):
            for q in range(step):
                rows.append([(i, base+q+j*step) for j in range(B)])
        for r in range(N):
            if (r//step) % B == 0:
                continue
            for u in range(r-step+1, r):
                for j in range(i+1):
                    arcs.append(((j, u), (i, r)))
    # One X per chunk is enough for the geometry.
    t = {(i, r): (r-step+.25 if r//step % B else -1)
         for i, step in enumerate(levels) for r in range(N)}
    assert all(t[x] <= t[y] and t[y] < x[1] < y[1] for x,y in arcs)
    return N, rows, levels, arcs, t


def check(B, h, trials):
    N, rows, levels, arcs, t = grid(B, h)
    d = 2*B
    rng = Random(7123)
    for _ in range(trials):
        s = t.copy()
        for x in rng.sample(list(t), rng.randrange(len(t)+1)):
            s[x] = x[1]
        for x, y in sorted(arcs, key=lambda a: a[1][1]):
            s[y] = max(s[y], s[x])
        active = {}
        used = [set() for _ in range(h)]
        for row in rows:
            for j, y in enumerate(row):
                if s[y] != t[y]:
                    continue
                i, r = y
                step = levels[i]
                for x in row[:j]:
                    if s[x] != x[1]:
                        continue
                    used[i].add(x[1])
                    half = step//2
                    left = ((r-step)//half+1)*half
                    assert r-step < left and left+half <= r
                    active[i, r//(B*step)] = range(left, left+half)
        for (i,_), hole in active.items():
            assert all(not used[j].intersection(hole) for j in range(i+1))
        for start in range(h):
            counts = [0]*(h+1)
            for r in range(N):
                hits = 0
                for i in range(start, h):
                    cut = active.get((i, r//(B*levels[i])))
                    if cut is None:
                        continue
                    hits += 1
                    if r in cut:
                        break
                else:
                    counts[hits] += 1
            for k in range(h+1):
                assert sum(counts[k:])*d**k <= N*(d-1)**k
    return trials


if __name__ == '__main__':
    print(sum(check(B,h,50) for B,h in product((2,3), (1,2,3))), 'grid restorations')
