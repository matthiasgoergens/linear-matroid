"""Check the binary lower bound using actual evaluation-column ranks."""
from math import comb


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def check(m):
    n, d = 2**m, m//2
    low = [i for i in range(n) if i.bit_count() <= d]
    high = [n-1-i for i in low]
    columns = [sum(1 << j for j, a in enumerate(low) if x & a == a)
               for x in range(n)]
    assert rank(columns[x] for x in low) == rank(columns[x] for x in high) == n//2
    for v in range(1, n):
        ones = [x for x in range(n) if (x & v).bit_count() % 2]
        # v ranges over all nonzero differences as well as all nonzero forms.
        assert len(ones) == n//2
        for mask in (ones, set(range(n)).difference(ones)):
            assert 2*rank(columns[x] for x in mask) == n//2 + comb(2*d, d)
    print(n, 'labels,', 2*(n-1), 'masks, average slack', comb(2*d, d)/2)


if __name__ == '__main__':
    for m in (1, 3, 5, 7, 9):
        check(m)
