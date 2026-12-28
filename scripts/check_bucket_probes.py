"""Check coarse scenarios, exchange witnesses and fractional LPs exactly."""
from itertools import combinations_with_replacement, product

from check_fractional_probes import check, packing


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def scan(rank, blocks):
    basis = 0
    for block in blocks:
        for bit in bits(block):
            if rank[basis | bit] > rank[basis]:
                basis |= bit
    return basis


def witness(rank, basis, prefix, own, other):
    end = prefix | own | other
    lam = rank[prefix | own]+rank[prefix | other]-rank[prefix]-rank[end]
    assert 0 <= lam <= min(own.bit_count(), other.bit_count())
    if lam:
        edges = [(u, v) for u in bits(other & ~basis) for v in bits(own & basis)
                 if rank[basis ^ u ^ v] == rank[basis]]
        assert edges
        for u, _ in edges:
            assert all(rank[basis ^ u ^ v] < rank[basis] for v in bits(basis & ~end))
    return lam


def test(m, low, high, stats):
    for b in range(2, m+2):
        for labels in combinations_with_replacement(range(b), m):
            Y = [sum(8 << i for i, t in enumerate(labels) if t == j) for j in range(b)]
            constraints = []
            cases = []
            p = 3*(b-1)
            for s in product(range(b), repeat=3):
                X = [sum(1 << i for i, t in enumerate(s) if t == j) for j in range(b)]
                a = scan(low, [v for pair in zip(Y, X) for v in pair])
                c = scan(high, [v for pair in zip(X, Y) for v in pair])
                w, h = a & 7, 7 & ~c
                f, g = w.bit_count(), h.bit_count()
                assert not (w & X[-1] or h & X[0])
                prefix = loss = other_loss = 0
                for x, y in zip(X, Y):
                    loss += witness(low, a, prefix, y, x)
                    other_loss += witness(high, c, prefix, x, y)
                    prefix |= x | y
                assert f+g+min(loss, other_loss) >= m
                if low == high:
                    assert f+g+loss == m
                cheap = sum(1 << (i*(b-1)+j) for i in range(3) for j in range(s[i], b-1))
                constraints.extend([(cheap, f), (((1 << p)-1) ^ cheap, g)])
                cases.append((s, w, h))
            for u, w, h in cases:
                for v, a, c in cases:
                    assert sum(v[i] <= u[i] for i in range(3) if w >> i & 1) <= a.bit_count()
                    assert sum(v[i] >= u[i] for i in range(3) if h >> i & 1) <= c.bit_count()
            gap = min(w.bit_count()+h.bit_count() for _, w, h in cases)
            weights = packing(p, constraints)
            assert gap <= 2*sum(weights) <= 2*gap
            assert all(sum(weights[i:i+b-1]) <= 1 for i in range(0, p, b-1))
            stats['programmes'] += 1
            stats['scenarios'] += len(cases)
            stats['ordered pairs'] += len(cases)**2
            stats['gap', gap] += 1


if __name__ == '__main__':
    check(test)
    # Uniform rank three allows a gap of two with three singleton buckets.
    from collections import Counter
    uniform = tuple(min(3, s.bit_count()) for s in range(64))
    stats = Counter()
    test(3, uniform, uniform, stats)
    assert stats['gap', 2] > 0
    print('uniform', stats)
