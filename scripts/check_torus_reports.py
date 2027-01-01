"""Check all directions and seam locations for small toroidal binary matrices."""
from collections import Counter
from random import Random


def run(p):
    rng = Random(998)
    m = p**3
    pts = [(x, z) for x in range(m) for z in range(m)]
    shifts = [(u, -u*u) for u in range(p)]+[(0, -1)]
    def idx(x, z):
        return (x % m)*m + z % m

    A = [sum(1 << idx(x-u, z-w) for u, w in shifts) for x, z in pts]

    def scan(order):
        pivots = {}
        winners = set()
        for i in order:
            v = 1 << i if i < m*m else A[i-m*m]
            while v:
                j = v.bit_length()
                if j not in pivots:
                    pivots[j] = v
                    winners.add(i)
                    break
                v ^= pivots[j]
        return winners

    cols = set(range(m*m, 2*m*m))
    assert scan(cols) == cols
    freq, hits = Counter(), Counter()
    for v in range(p):
        for b in range(m):
            order, expected, unused = [], set(), cols.copy()
            for a in range(m-1, -1, -1):
                for x in range(m):
                    z = (a-b-2*v*x) % m
                    r = idx(x,z)
                    if a >= m-p*p:
                        order.append(r)
                        expected.add(r)
                        freq[r] += 1
                    else:
                        y = m*m + idx(x+v, z-v*v)
                        unused.remove(y)
                        hits[r,y] += 1
                        pair = [r,y]
                        if rng.randrange(2):
                            pair.reverse()
                        order.extend(pair)
                        expected.add(pair[0])
            order.extend(sorted(unused))
            freq.update(unused)
            assert scan(order) == expected
            pos = {i: j for j,i in enumerate(order)}
            def peak(x):
                lo, hi = 0, m
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    if pos[idx(x,mid)] < pos[idx(x,0)]:
                        lo = mid
                    else:
                        hi = mid
                return lo
            z0, z1 = peak(0), peak(1)
            assert m-1-z0 == b and (z0-z1) % m == 2*v
    assert len(freq) == 2*m*m and set(freq.values()) == {m}
    assert max(hits.values()) <= m
    print(f'p={p}, n={2*m*m}, checked {p*m} orders and all event frequencies')


if __name__ == '__main__':
    run(2)
    run(4)
