"""Exact integer averages over the two coins per label. Direct rank scans."""
from itertools import product
from math import prod
from check_batch_repair import scan, vamos
from check_mixed_fibres import graph


def check(rank, order, rows):
    ground = set(order)
    outside = ground - rows
    truth = scan(rank, set(), order)

    def solve(a, b, won, live):
        assert not won & live and won | live <= a | b
        answer = won | scan(rank, (rows-a) | won, [x for x in order if x in live])
        assert answer == scan(rank, rows-a, [x for x in order if x in a | b])
        return answer

    def keep(r, seq, tested, basis):
        prefix, result = set(), set()
        for x in seq:
            if x in tested and r(prefix | {x}) > r(prefix):
                result.add(x)
            if x in basis:
                prefix.add(x)
        return result

    def row_filter(a, b, f):
        e = rows | b
        return keep(lambda y: len(y)+rank(e-y)-rank(e), reversed(order),
                    rows, (a | b)-f)

    def out_filter(a, f):
        return keep(lambda y: rank((rows-a) | y), order, outside, f)

    bias_x = bias_b = paid = live = errors = initial = 0
    graphs = {}
    for coins in product(range(3), repeat=len(order)):
        mass = prod((6, 2, 1)[c] for c in coins)
        sample = {x for x,c in zip(order, coins) if c}
        extra = {x for x,c in zip(order, coins) if c == 2}
        s, t = sample & rows, sample & outside
        f = solve(s, t, set(), sample)
        w, u = t & f, s-f
        tt, ss = w | (extra & t), u | (extra & s)
        v, y = row_filter(s,t,f), out_filter(s,f)
        g = solve(rows, tt, (rows-v) | w, v | (tt-w))
        j = solve(ss, outside, set(), y | (ss-u))
        # Reuse the first answer on the thinned sample and filter there.
        ff = f & (ss | tt)
        assert ff == solve(ss, tt, set(), ss | tt)
        vv, yy = row_filter(ss, tt, ff), out_filter(ss, ff)
        assert vv <= v and yy <= y
        assert g == solve(rows, tt, (rows-vv) | w, vv | (tt-w))
        assert j == solve(ss, outside, set(), yy | (ss-u))
        a = frozenset((rows-s) | f)
        if a not in graphs:
            graphs[a] = graph(rank, order, a)
        adj = graphs[a]
        lost = {i for i in adj if adj[i] & sample and not adj[i] & (ss | tt)}
        assert lost == (v | y) - (vv | yy)
        b, x = row_filter(ss,outside,j), out_filter(rows,g)
        wrong = (rows-g) | (j & outside)
        rest = (b | x)-wrong
        assert wrong <= b | x and (truth ^ rows)-rest == wrong
        solve(rows, outside, (rows-b) | (j & outside), rest)
        assert len(g & outside)+len(ss-j) <= len(wrong)
        bias_x += mass*(len(x)+6*len(w)-9*len(g & outside))
        bias_b += mass*(len(b)+6*len(u)-9*len(ss-j))
        paid += mass*(len(sample)+len(v)+len(tt-w)+len(y)+len(ss-u))
        initial += mass*(len(w)+len(u))
        live += mass*len(rest)
        errors += mass*len(wrong)
    n = len(order)*9**len(order)
    assert bias_x == bias_b == 0
    assert 9*paid == 4*n+24*initial
    assert 9*paid+4*live <= 4*n+32*errors and live <= 8*errors


if __name__ == '__main__':
    count = 0
    for r in (lambda a: min(len(a), 2),
              lambda a: len({0 if x < 2 else x for x in a if x != 4})):
        for mask in product(range(2), repeat=5):
            check(r, list(range(5)), {x for x,b in enumerate(mask) if b})
            count += 3**5
    for rows in (set(), set(range(8)), {0,1,2,3}, {0,2,4,6}, {1,2,3,5,7}):
        check(vamos, [6,1,3,7,0,2,4,5], rows)
        count += 3**8
    print(count, 'weighted cases passed')
