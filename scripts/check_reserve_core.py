"""Check the embedding with the original arbitrary core rank oracle."""
from itertools import product


def check(n, rank):
    r = rank((1 << n)-1)
    q = n-r

    def size(u, v, s):
        return min(2*n, u+v+s.bit_count(), 2*q+v+rank(s))

    def fits(u, v, s):
        return size(u, v, s) == u+v+s.bit_count()

    E = (1 << n)-1
    assert size(q, r, E) == size(2*q, 2*r, 0) == 2*n
    # Dynamic table of all splits witnessing one colour after both
    # copies of every early anchor have been chosen.
    left, right = [], []
    for s in range(1 << n):
        l = h = 0
        for i, (u, v) in enumerate(product(range(2*q+1), range(2*r+1))):
            l |= fits(q+u, v, s) << i
            h |= fits(3*q-u, 2*r-v, s) << i
        left.append(l)
        right.append(h)
    for s, t in product(range(1 << n), repeat=2):
        assert bool(left[s] & right[t]) == (rank(s) == s.bit_count() and rank(t) == t.bit_count())
    # Extreme predecessor sets in the two local problems.
    if q:
        assert size(2*q-2, r, 0) < size(2*q-1, r, 0)
        assert size(2*q+1, r, 0) == size(2*q, r, 0)
    if r:
        assert size(2*q, r-1, E) < size(2*q, r, E)
        assert size(2*q, r+2, E) == size(2*q, r+1, E)
    return 4**n


if __name__ == '__main__':
    from check_batch_repair import vamos
    from check_reservation_paths import families
    total = count = 0
    for bases in families():
        ranks = [max((s & b).bit_count() for b in bases) for s in range(64)]
        total += check(6, ranks.__getitem__)
        count += 1
    for n in range(7):
        for r in range(n+1):
            total += check(n, lambda s: min(s.bit_count(), r))
            count += 1
    ranks = [vamos({i for i in range(8) if s >> i & 1}) for s in range(256)]
    total += check(8, ranks.__getitem__)
    print(count+1, 'cores,', total, 'coloured subset pairs')
