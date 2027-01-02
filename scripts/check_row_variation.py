"""Enumerate public ideals, exchanges, and charged rows of the binary family."""
from itertools import combinations


def check(k):
    x = [('x', i) for i in range(k)]
    z = [('z', i) for i in range(1, k)]
    b = [('b', i) for i in reversed(range(1, k))]
    t = ('t', 0)
    chain = [t] + b
    p, q = x + chain + z, chain + x + z
    v = {a: 1 << a[1] for a in p}
    v[t] = (1 << k) - 1

    def span(K):
        s = {0}
        for a in K:
            s |= {u ^ v[a] for u in s}
        return s

    def greedy(order):
        return {a for i, a in enumerate(order) if v[a] not in span(order[:i])}

    G = set(chain)
    assert greedy(q) == G and greedy(p) == set(x)
    P = set(combinations(chain, 2)) | set(combinations(x, 2))
    A = P | {(y, a) for y in G for a in set(p)-G if v[a] not in span(G-{y})}
    for i in p:
        A |= {(u, w) for u, j in A if j == i for h, w in A if h == i}
    assert all(q.index(i) < q.index(j) for i, j in A)
    assert all((t, a) in A for a in x)
    assert all((u, w) not in A and (w, u) not in A for u, w in zip(x[1:], z))

    ideals, edges = [], set()
    for i in range(k+1):
        for j in range(k+1):
            for mask in range(1 << len(z)):
                K = set(x[:i]+chain[:j]) | {u for h, u in enumerate(z) if mask >> h & 1}
                ideals.append(K)
                if i == k:
                    continue
                s = span(K)
                if v[x[i]] not in s:
                    for a in set(chain[j:j+1]+z) - K:
                        if v[x[i]] ^ v[a] in s:
                            edges.add((x[i], a))

    covered = {(a, t) for a in x} | set(zip(x[1:], z))
    assert covered <= edges
    skipped = {a: {w for u, w in edges - covered if u == a} for a in x}

    def protects(i, K):
        s = span(set(x[:i]) | K)
        return v[x[i]] not in s and all(v[w] in s for w in skipped[x[i]])

    for i, a in enumerate(x):
        K = set(z[i:])
        assert protects(i, K)
        assert v[a] in span(K | set(x[:i]) | {t})
        assert all(w in skipped[a] for w in z[i:])
    assert max(sum(protects(i, K) for i in range(k)) for K in ideals) == 1
    print(k, 'misses, one forced row,', len(ideals), 'ideals checked')


for size in range(2, 8):
    check(size)
