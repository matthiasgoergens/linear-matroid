"""Check the staircase family. The small case examines every comparison."""
from itertools import combinations


def world(n, half, offset):
    # n counts cells, each containing two consecutive labels.
    period = 2 * half
    end = offset + period * ((n - offset) // period)
    order = list(range(2 * offset))
    winners = set(range(0, 2 * offset, 2))
    for start in range(offset, end, period):
        right = range(2 * (start + half), 2 * (start + period))
        order.extend(right)
        order.extend(range(2 * start, 2 * (start + half)))
        winners.update(right)
    order.extend(range(2 * end, 2 * n))
    winners.update(range(2 * end, 2 * n, 2))
    assert len(winners) == n and sorted(order) == list(range(2*n))
    return order, winners


def greedy(n, order):
    room = list(range(1, n+1))
    out = set()
    for x in order:
        i = x // 2
        if min(room[i:]):
            out.add(x)
            for j in range(i, n):
                room[j] -= 1
    return out


def check(d):
    assert d % 4 == 0
    top = d * 2**(d-1)
    n = 8 * top
    i = 3 * top
    worlds = [world(n, d * 2**j, r * 2**(j+1))
              for j in range(d) for r in range(d)]
    assert len({frozenset(w) for _,w in worlds}) == d*d
    for x in range(4*top,12*top):
        assert 2*sum(x in w for _,w in worlds) == d*d
    hit = [w for order,w in worlds if order.index(2*(i+top)) < order.index(2*i)]
    assert 2*len(hit) == d
    for x in range(2*i,2*i+top//2):
        assert 4*sum(x in w for w in hit) <= len(hit)
    if d == 4:
        masks = [0] * (2*n)
        for j,(order,w) in enumerate(worlds):
            assert greedy(n,order) == w
            for x in w:
                masks[x] |= 1 << j
        # A reversed cross-cell comparison occurs precisely on a zero-one
        # cell transition within a single full block. Check using actual orders.
        positions = [dict(zip(order, range(2*n))) for order,_ in worlds]
        worst = 0
        for x,y in combinations(range(2*n), 2):
            flipped = sum(1 << j for j,p in enumerate(positions) if p[x] > p[y])
            assert not (flipped & masks[x]) and (flipped & masks[y]) == flipped
            worst = max(worst, flipped.bit_count())
        assert worst <= 3*d
        print('largest reversal count',worst,'of',d*d)
    print(d*d, 'distinct bases on', 2*n, 'labels,',len(hit),'top hits')


if __name__ == '__main__':
    check(4)
    check(8)
