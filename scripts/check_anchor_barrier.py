"""Check the forced comparisons on actual binary matroid bases."""
from itertools import product, permutations
from check_fractional_probes import check
from check_probe_pool import bits
from check_boundary import greedy


def xor_all(words):
    ans = 0
    for w in words:
        ans ^= w
    return ans


def construct(k, variant=False):
    m = 2*k+1
    h = m//3
    L, R, C = range(h), range(h, 2*h), range(2*h, m)
    e = [1 << i for i in range(m)]
    l, r, c = (sum(e[i] for i in block) for block in (L, R, C))
    pairs = [(e[a], e[b]) for a, b in product(L, R)]
    pairs += [(e[i], e[i]) for i in [*L, *R]]
    pairs += [(l ^ e[i], e[i]) for i in C]
    pairs += [(l, c ^ r)]
    if variant:
        S, T = range(k+1), range(k+1, m)
        t = sum(e[j] for j in T)
        pairs = [(e[i], v) for i in S for v in [e[i] ^ t, *(e[j] for j in T)]]
        pairs += [(e[j], e[j]) for j in T]
    d = len(pairs)
    U = [sum(1 << j for j, (u, _) in enumerate(pairs) if u & bit) for bit in e]
    V = [sum(1 << j for j, (_, v) in enumerate(pairs) if v & bit) for bit in e]
    for i, row in enumerate(U):
        assert [((row & col).bit_count() % 2) for col in V] == [int(i == j) for j in range(m)]
    # Extend U to a square invertible W by projecting coordinate rows to ker V.
    rows = U[:]
    pivots = {}
    for j in range(d):
        w = (1 << j) ^ xor_all(U[i] for i in range(m) if (V[i] >> j) & 1)
        while w:
            p = w.bit_length()-1
            if p not in pivots:
                pivots[p] = w
                rows.append(w)
                break
            w ^= pivots[p]
    assert len(rows) == d
    W = [sum(1 << i for i, row in enumerate(rows) if row >> j & 1) for j in range(d)]
    for i in range(m):
        assert xor_all(W[j] for j in range(d) if V[i] >> j & 1) == e[i]
    cols = [1 << i for i in range(d)] + W
    A, B = list(range(d)), list(range(d, 2*d))
    Y, Z = A[:m], A[m:]
    assert len(greedy(cols, (), B)) == d
    forced = set()
    def questions():
        if variant:
            for i in S:
                for j in range(k+1):
                    v = V[i] if not j else V[i] ^ V[k+j]
                    yield i, d+i*(k+1)+j, list(T), U[i], v
        else:
            for a, b, i in product(L, R, C):
                left = [b] + [j for j in Y if j not in (a, b, i)][:k-1]
                yield i, d+a*h+b-h, left, U[a] ^ U[i], V[b] ^ V[i]

    for i, x, left, u, v in questions():
        right = [j for j in Y if j not in left and j != i]
        assert u & v == 1 << (x-d)
        before = left + [j for j in B if not (u >> (j-d)) & 1]
        after = [j for j in B if j != x and (u >> (j-d)) & 1] + right
        p = before + [i, x] + after
        q = before + [x, i] + after
        # Every permitted comparison except (i,x) is identical.
        assert sorted(p) == sorted(q) == Y+B
        assert len(set(greedy(cols, (), Z+p))-set(A)) <= k
        assert len(set(greedy(cols, (), q+Z))-set(B)) <= k
        forced.add((i, x))
    assert len(forced) == ((k+1)**2 if variant else h*h*len(C))
    return len(forced)


def audit(m, low, high, stats, d=3):
    if m % 2 == 0:
        return
    k = m//2
    X = (1 << d)-1
    Y = ((1 << m)-1) << d
    dual = [s.bit_count()+high[(X | Y)-s]-d for s in range(1 << (d+m))]
    for pool in range(X+1):
        full = Y | pool
        median = False
        for y in bits(Y):
            a = full-y
            while True:
                b = full-y-a
                if (a & Y).bit_count() == k and low[a+y] > low[a] and dual[b+y] > dual[b]:
                    median = True
                    break
                if not a:
                    break
                a = (a-1) & (full-y)
        ambiguous = False
        for order in permutations(bits(full)):
            a = u = v = 0
            for z in order:
                b = full-a-z
                if z & pool:
                    u += low[a+z]-low[a]
                    v += dual[b+z]-dual[b]
                a += z
            ambiguous |= max(u, v) <= k
            stats['orders'] += 1
        assert median == ambiguous
        assert not median or pool != X
        stats['pools'] += 1
        stats['ambiguous'] += ambiguous


if __name__ == '__main__':
    check(audit)
    print('forced comparisons', [construct(k) for k in range(1, 13)])
    print('forced outsiders', [construct(k, True) for k in range(1, 13)])
