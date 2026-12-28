"""All matroids and union/intersection-closed quota families on four labels."""
from itertools import permutations, combinations
from functools import cache

n = 4
E = (1 << n) - 1
bits = tuple(1 << i for i in range(n))
sets = range(E+1)
orders = list(permutations(bits))


def lattices():
    for mask in range(1 << (E-1)):
        f = {0, E} | {s for s in range(1, E) if mask >> (s-1) & 1}
        if all(a & b in f and a | b in f for a in f for b in f):
            yield f


def matroids():
    for r in range(n+1):
        candidates = [s for s in sets if s.bit_count() == r]
        for k in range(1, len(candidates)+1):
            for bases in combinations(candidates, k):
                if all(any(y & b & ~a and a ^ x ^ y in bases for y in bits)
                       for a in bases for b in bases for x in bits if x & a & ~b):
                    yield bases


def check(bases, families):
    rank = [max((a & b).bit_count() for b in bases) for a in sets]

    @cache
    def scan(order, deleted=0, contracted=0, dual=False):
        a = contracted
        table = dual_rank if dual else rank
        for x in order:
            if not x & deleted and table[a | x] > table[a]:
                a |= x
        return a ^ contracted

    r = rank[E]
    dual_rank = [s.bit_count() - r + rank[E ^ s] for s in sets]
    for f in families:
        allowed = [a for a in sets if a.bit_count() == r and
                   all((a & u).bit_count() <= rank[u] for u in f)]

        def predict(order):
            return max(allowed, key=lambda a: tuple(bool(a & x) for x in order))

        for y in allowed:
            tight = {u for u in f if (y & u).bit_count() == rank[u]}
            a = 0
            while a != E:
                u = min((u for u in tight if a != u and a & u == a), key=int.bit_count)
                layer = u ^ a
                if not a:
                    seq = ()
                    losses = 0
                seq += tuple(sorted((x for x in bits if x & layer), key=lambda x: not x & y))
                losses += rank[u] - rank[a | (y & u)]
                a = u
            b = scan(seq)
            assert predict(seq) == y and (b & ~y).bit_count() == losses
            assert all((b & u).bit_count() == rank[u] for u in tight)
            for order in orders:
                if predict(order) == y:
                    assert (scan(order) & ~y).bit_count() <= losses
                    assert b & y & ~scan(order, y & ~b) == 0
                    p = scan(order, y & ~b, y & b)
                    q = scan(order[::-1], b & ~y, E ^ (b | y), True)
                    assert p.bit_count() == q.bit_count() == losses and not p & q
                    assert not scan(order) & ~y & ~p
                    assert not y & ~scan(order) & ~q
                    fixed = y & ~q
                    assert fixed | scan(order, E & ~(y | p), fixed) == scan(order)


if __name__ == '__main__':
    fs, ms = list(lattices()), list(matroids())
    for m in ms:
        check(m, fs)
    print(len(ms), 'matroids x', len(fs), 'lattices x', len(orders), 'orders')
