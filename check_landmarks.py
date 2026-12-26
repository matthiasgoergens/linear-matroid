"""Check hidden witnesses, not the comparison search. Positions zero-based."""
from random import Random


def trials(n, windows, rng, stats):
    # Independent oracle for the quota matroid dual to job assignment.
    universe = set(range(n))
    def independent(xs):
        free = universe - xs
        for l, r in windows:  # deadline order
            a = min((x for x in free if l <= x <= r), default=None)
            if a is None:
                return False
            free.remove(a)
        return True
    w = rng.sample(range(1, n+1), n)
    g = set()
    t = [-1]*n
    for i, x in enumerate([None]+sorted(universe, key=w.__getitem__)):
        if i and independent(g | {x}):
            g.add(x)
        for z in universe:
            if t[z] < 0 and (z in g or not independent(g | {z})):
                t[z] = i
    assert min(t) >= 0
    for x in g:
        for y in universe-g:
            if independent((g-{x})|{y}):
                stats[0] += 1
                l, r = sorted((x,y))
                assert w[x] == t[x] <= max(t[l:r+1]) == t[y] < w[y]
    exercise(t, w, rng, stats)


def exercise(t, w, rng, stats):
    n = len(t)
    nodes = []
    def build(l, r):
        if l >= r:
            return
        peak = max(t[l:r])
        nodes.append((l,r,peak))
        j = l
        for i in range(l,r):
            if t[i] == peak:
                build(j,i)
                j = i+1
        build(j,r)
    build(0,n)
    # A spine node inherits the maximum of the descendant marks.
    # Paint only at marks or branch points, including the incoming path.
    marked = set()
    cells = {}
    for s in (n,n//2,n//4,2):
        marked.update(v for v in nodes if rng.randrange(7) == 0)
        low = [n]*n
        high = [0]*n
        active = set()
        def paint(l,r,top):
            inside = [v for v in marked if l <= v[0] and v[1] <= r]
            if not inside:
                return
            peak = max(t[l:r])
            kids = []
            j = l
            for i in range(l,r):
                if t[i] == peak:
                    active.add(i)
                    if any(j <= a and b <= i for a,b,_ in inside):
                        kids.append((j,i))
                    j = i+1
            if any(j <= a and b <= r for a,b,_ in inside):
                kids.append((j,r))
            if (l,r,peak) in marked:
                low[l:r] = [peak]*(r-l)
            if (l,r,peak) in marked or len(kids)>1:
                a,b = top
                high[a:b] = [max(v[2] for v in inside)]*(b-a)
                top = None
            for a,b in kids:
                paint(a,b,top or (a,b))
        paint(0,n,(0,n))
        for p in (low,high):
            assert sum(x!=y for x,y in zip(p,p[1:])) <= 4*len(marked)
        for i in active:
            assert high[i] == max(v for l,r,v in marked
                                  if max(t[min(i,l):max(i+1,r)]) <= t[i])
        for l in range(0,n,s):
            if len(set(low[l:l+s])) == len(set(high[l:l+s])) == 1:
                cells[l,s] = low[l], high[l], active
    for side in (0,1):
        sign = 1 if side == 0 else -1
        packs = {}
        rep = {}
        s = 1
        while s <= n:
            cap = 1 << ((s.bit_length()-1)//2)
            for l in range(0,n,s):
                p = []
                if s == 1:
                    p = [[l]]
                else:
                    for group in sorted(packs[l,s//2]+packs[l+s//2,s//2],
                                        key=lambda g: sign*w[g[-1]]):
                        if not p or len(p[-1])+len(group)>cap:
                            p.append([])
                        p[-1].extend(group)
                packs[l,s] = p
                for group in p:
                    for x in group:
                        rep[x,s] = group[-1]
            s *= 2
        charges = {}
        for (l,s), prices in cells.items():
            for x in range(l,l+s):
                if (side and x not in prices[2]) or not (w[x] > t[x] if side else w[x] <= t[x]):
                    continue
                def good(i, threshold):
                    return w[i] > threshold if side else w[i] <= threshold
                if not good(x, prices[side]) or good(rep[x,s], prices[side]):
                    continue
                u = 1
                while u <= s:
                    a = min(k for k in (n,n//2,n//4,2)
                            if k>=u and (x//k*k,k) in cells)
                    price = cells[x//a*a,a][side]
                    if not good(rep[x,u], price):
                        stats[1+side] += 1
                        assert u>1 and good(rep[x,u//2],price)
                        key = (x//u,u)
                        assert charges.setdefault(key,rep[x,u]) == rep[x,u]
                        break
                    u *= 2
                else:
                    raise AssertionError('missing charge')


if __name__ == '__main__':
    rng = Random(1457)
    stats = [0,0,0]
    for _ in range(500):
        n = 16
        jobs = [(rng.randrange(i+1),rng.randrange(i,n))
                for i in rng.sample(range(n),rng.randrange(n+1))]
        trials(n,sorted(jobs,key=lambda p:p[1]),rng,stats)
    for _ in range(1000):
        n = 64
        exercise([rng.randrange(n+1) for _ in range(n)],
                 rng.sample(range(1,n+1),n),rng,stats)
    assert min(stats)>0
    print('exchange checks and upper/lower charges', stats)
