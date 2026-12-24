"""Reference implementation of ordered hereditary blocks with slot forecasts."""
from fractions import Fraction
from random import Random
from math import log2
from check_boundary import greedy


def solve(n, less, good, menu, rng, witness=None):
    # Each proposal is a vector of ordered block indices, ties allowed.
    weights = [Fraction(1, len(menu)) for _ in menu]
    initial = weights[:]
    penalties = [0]*len(menu)
    checks = probes = searches = volume = 0

    def compare(x,y):
        nonlocal checks
        checks += 1
        return less(x,y)

    def locate(x, anchors):
        nonlocal probes, searches
        searches += 1
        expected = [sum(a[y] < a[x] for y in anchors) for a in menu]
        def prob(i,j):
            d = abs(i-j)
            return Fraction(1, 3*(d+1)*(d+2))
        mass = [sum(w*prob(i,j) for w,j in zip(weights,expected))
                for i in range(len(anchors)+1)]
        assert sum(mass) <= sum(weights)
        lo, hi = 0, len(anchors)
        while True:
            probes += 1
            total = sum(mass[lo:hi+1])
            t = 0
            for i in range(lo,hi+1):
                t += mass[i]
                if 2*t >= total:
                    break
            if i and compare(x, anchors[i-1]):
                hi = i-1
            elif i < len(anchors) and compare(anchors[i], x):
                lo = i+1
            else:
                break
            assert 2*sum(mass[lo:hi+1]) <= total
        if witness is not None:
            j = sum(witness[y] < witness[x] for y in anchors)
            assert j <= i <= j+4
        for k,j in enumerate(expected):
            weights[k] *= prob(i,j)
            penalties[k] += log2(1+abs(i-j))
        return i

    def coalesce(parts):
        result = []
        for a in parts:
            if result and good(result[-1]+a):
                result[-1].extend(a)
            else:
                result.append(a)
        return result

    def select(xs, k):
        if len(xs) == 1:
            return xs[0]
        x = rng.choice(xs)
        left, right = [], []
        for y in xs:
            if y != x:
                (left if compare(y,x) else right).append(y)
        if k == len(left):
            return x
        return select(left,k) if k < len(left) else select(right,k-len(left)-1)

    def refine(xs):
        if not xs:
            return []
        if good(xs):
            return [xs]
        mid = select(xs,len(xs)//2)
        low, high = [], []
        for x in xs:
            (low if x != mid and compare(x,mid) else high).append(x)
        return refine(low)+refine(high)

    def rec(xs):
        nonlocal volume
        volume += len(xs)
        if len(xs) <= 1:
            return [xs] if xs else []
        while True:
            sample = [x for x in xs if rng.randrange(2)]
            if len(sample) < len(xs):
                break
        blocks = rec(sample)
        anchors, gaps = [], [[]]
        for a in blocks:
            lo = hi = a[0]
            for x in a[1:]:
                if compare(x,lo):
                    lo = x
                if compare(hi,x):
                    hi = x
            anchors.append(lo)
            gaps.append([x for x in a if x != lo and x != hi])
            if lo != hi:
                anchors.append(hi)
                gaps.append([])
        for x in xs:
            if x not in sample:
                gaps[locate(x,anchors)].append(x)
        parts = []
        for i,g in enumerate(gaps):
            parts.extend(refine(g))
            if i < len(anchors):
                parts.append([anchors[i]])
        return coalesce(parts)

    result = rec(list(range(n)))
    assert searches <= n
    assert probes-searches <= -log2(sum(weights))+1e-8
    for w,c in zip(initial,penalties):
        assert probes <= searches*(1+log2(6))-log2(w)+2*c+1e-8
    return result, checks, volume


if __name__ == '__main__':
    rng = Random(465)
    total = 0
    for index in range(500):
        n = rng.randrange(2,40)
        order = rng.sample(range(n),n)
        rank = {x:i for i,x in enumerate(order)}
        less = lambda x,y: rank[x] < rank[y]
        if index % 2:
            # Identical binary columns form a colour class.
            cols = [rng.randint(0,4) for _ in order]
            good = lambda a: len({cols[x] for x in a}) <= 1
        else:
            forbidden = [set(rng.sample(order,rng.randint(2,min(5,n)))) for _ in order]
            good = lambda a: not any(f <= set(a) for f in forbidden)
        a = [0]*n
        parts = []
        for x in order:
            if not parts or not good(parts[-1]+[x]):
                parts.append([])
            parts[-1].append(x)
            a[x] = len(parts)-1
        menu = [[rng.randrange(n) for _ in order] for _ in range(4)]
        if index % 3:
            menu.append(a)
        blocks, cost, volume = solve(n,less,good,menu,rng,a)
        assert all(good(b) for b in blocks)
        assert all(not good(b+c) for b,c in zip(blocks,blocks[1:]))
        assert [x for b in blocks for x in sorted(b,key=rank.get)] == order
        if index % 2:
            assert all(less(x,y) for i,b in enumerate(blocks)
                       for later in blocks[i+1:] for x in b for y in later)
            assert blocks and greedy(cols,(),order) == greedy(cols,(),[min(b,key=rank.get) for b in blocks])
        total += cost
    print('500 exact partitions, including 250 binary matroid checks,',total,'comparisons')
