"""Test shifted layouts by computing their relaxed prefix ranks, including pendant bits."""
from itertools import permutations


def rank(xs):
    pivots = {}
    for x in xs:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def proxy(cols, layout, X):
    # Minimise over path and leaf bits. Each vertex reads its two
    # whole path shores, its own label only when the pendant bit is set.
    r = rank(cols)
    dp = {0: 0}
    for i,x in enumerate(layout):
        nxt = {}
        for left,old in dp.items():
            for right in range(1 if i+1 == len(layout) else 2):
                others = (layout[:i] if left else []) + (layout[i+1:] if right else [])
                for leaf in range(2):
                    local = rank(cols[j] for j in others + ([x] if leaf else []))
                    pendant = rank(cols[j] for j in layout if (x in X if j == x else leaf))
                    cost = old + local + pendant - (leaf+right)*r
                    nxt[right] = min(nxt.get(right,cost),cost)
        dp = nxt
    return dp[0]


def test(m, D):
    assert 2*D <= m
    S,B,Y,T = [list(range(i*m,(i+1)*m)) for i in range(4)]
    # Unit triangular A. Only invertibility is needed for this upper bound.
    cols = [1<<i for i in S+B]
    cols += [(1<<(m+i)) | ((1<<(i+1))-1) for i in S]
    cols += [((1<<m)-(1<<i))<<m for i in S]
    layout = S + Y[D:2*D] + B[:D] + Y[:D]
    cuts = list(range(D,m-D,D)) + [m-D]
    for j,k in zip(cuts,cuts[1:]):
        layout += Y[j+D:k+D] + B[j:k]
    layout += B[-D:]
    layout += T
    expected = set(S+B[:-D]+Y[:D])
    checks = 0
    # The count on every true prefix, allowing any order inside buckets.
    for j,k in zip([0]+cuts,cuts+[m]):
        for perm in permutations(range(j,k)):
            prefix = set(S+B[:j]+Y[:j])
            for i in perm:
                for x in (B[i],Y[i]):
                    prefix.add(x)
                    assert proxy(cols,layout,prefix) == len(prefix & expected), (m,D,perm,x)
                    checks += 1
    return checks


if __name__ == '__main__':
    print(sum(test(m,D) for m,D in [(2,1),(4,1),(4,2),(6,2),(7,2),(8,3),(9,3),(10,3),(12,4)]),
          "shifted layout prefix ranks checked")
