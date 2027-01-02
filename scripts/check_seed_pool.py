"""Exact small checks for notes/sampling/SEED_POOL.md. No solver libraries."""
from itertools import permutations

# Target a,b,c,d then the other member of each pair.
a, b, c, d = range(4)
pairs = [17 << i for i in range(4)]
holes = {pairs[i] | pairs[j] for i, j in [(a,b), (a,c), (a,d), (b,c), (b,d)]}


def vamos(S):
    return 3 if S in holes else min(4, S.bit_count())


def fraction(S):
    # Twice the coverage rank, truncated at five units
    return min(5, 2*(S & 1) + 2*bool(S & 4) + 2*bool(S & 8)
               + bool(S & 2)*(2-bool(S & 4)-bool(S & 8)))


def check_rank(r, n, units=1):
    assert r(0) == 0
    for S in range(1 << n):
        for i in range(n):
            T = S | (1 << i)
            delta = r(T)-r(S)
            assert 0 <= delta <= units
            for j in range(n):
                assert delta >= r(T | (1 << j))-r(S | (1 << j))


def after(S, earlier):
    # If c precedes d, require b,c parallel. Otherwise use b,d.
    return min(2, S.bit_count()-int(bool(S & 2) and bool(S & (1 << earlier))))


def main():
    check_rank(vamos, 8)
    assert vamos(15) == vamos(240) == 4
    for i in (b,c,d):
        assert vamos(pairs[a] | (16 << i)) == vamos(pairs[a] | pairs[i])
    check_rank(fraction, 4, 2)
    for j in (c,d):
        check_rank(lambda S: after(S,j), 4)
    counts = [0]*5
    tests = set()
    for order in permutations(range(8)):
        if any(order.index(i+4) > order.index(i) for i in (b,c,d)):
            continue
        earlier = min((c,d), key=order.index)
        S = wins = 0
        for i in order:
            T = S | (1 << i)
            if i < 4 and vamos(T) > vamos(S):
                X, Y = S & 15, T & 15
                tests.add((X,i))
                wins += 1
                assert X.bit_count() < 3
                assert fraction(Y)-fraction(X) == 2
                assert after(Y,earlier)-after(X,earlier) == 1
            S = T
        counts[wins] += 1
    assert sum(counts) == 5040 and counts[2] > 0 and sum(counts[3:]) == 0
    expected = [{0,2,4,8,6,10}, {0,1}, {0,1,8}, {0,1,4}]
    assert tests == {(X,i) for i,row in enumerate(expected) for X in row}
    print('Legal orders by target wins:',counts,'distinct tests:',len(tests))


if __name__ == '__main__':
    main()
