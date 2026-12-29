"""Check the crossing-rectangle construction including both full binary bases."""
from rectangle_pairs import check_matching, core, factor


def step(old, b):
    """Insert two copies of old in every gap between b crossing bars."""
    assert b >= 2
    f, d, p, q = old
    e, v = factor(core(f, d))
    n, r = len(f), len(v)
    F, D = [0]*(b*r), [0]*(b*r)
    # Signed sorting keys of endpoint blocks along each axis. Use even
    # magnitudes for bar boundaries and odd magnitudes for whole copies.
    P, Q = {}, {}
    for i in range(b):
        width, height = 2*(i+1), 2*(b-i)
        xs = [2*(i*r+k) for k in range(r)]
        ys = [x+1 for x in xs]
        P[-width], P[width] = xs, ys
        Q[-height], Q[height] = ys, xs

    for j in range(b-1):
        for se in (True, False):
            start = len(F)
            sign = 1 if se else -1
            P[sign*(2*j+3)] = [2*start+x for x in p]
            Q[-sign*(2*(b-j)-1)] = [2*start+x for x in q]
            F.extend(x << start for x in f)
            D.extend(x << start for x in d)
            # Each ordered pair of distinct bars has one two-step route.
            via, out = (D, F) if se else (F, D)
            for i in (range(j+1) if se else range(j+1, b)):
                for k, row in enumerate(v):
                    via[i*r+k] |= row << start
            target = j+1 if se else j
            for k, row in enumerate(e):
                out[start+k] |= row << (target*r)

    def order(groups):
        return [x for key in sorted(groups) for x in groups[key]]
    return F, D, order(P), order(Q)


def check(branches):
    old = [0], [0], [0, 1], [1, 0]
    n = r = 1
    for b in branches:
        old = step(old, b)
        n, r = 2*(b-1)*n+b*r, (2*b-1)*r
        assert len(old[0]) == n and len(factor(core(*old[:2]))[1]) == r
    print(branches, *check_matching(*old, r))


if __name__ == '__main__':
    print('branches n rank_delta basis_size extras diagonal swaps')
    for sizes in [(), (2,), (3,), (3, 3), (3, 3, 3), (2, 3, 4), (5, 5, 5), (2, 3, 4, 5)]:
        check(sizes)
