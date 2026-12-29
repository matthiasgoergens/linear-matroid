"""Check mixed public and hidden improving edges with simultaneous span reuse."""
from itertools import permutations
from check_rank_list import bits, small_matroids, subsets


def check(r, b, order):
    before = {}
    p = win = 0
    for x in order:
        before[x] = p
        if r[p | x] > r[p]:
            win |= x
        p |= x
    hit = {x: sum(y for y in bits(b & ~before[x]) if r[(b ^ y) | x] == r[b])
           for x in bits(p ^ b)}
    cases = strict = lifted = 0
    for g in subsets(b):
        if not g:
            continue
        c = b ^ g

        def price(a, t):
            return 2*(r[c | t] - r[c]) + (a & ~t).bit_count()

        def cap(a):
            return min(price(a, t) for t in subsets(a))

        def check_report(a, known):
            nonlocal cases, strict, lifted
            active = sum(x for x, rows in hit.items() if rows & a & ~known[x])
            for h in subsets(active):
                if cap(h) != cap(active):
                    continue
                for s in subsets(a):
                    public = sum(x for x, rows in known.items() if rows & s)
                    report = h | public
                    actual = active | public
                    cases += 1
                    strict += actual != report
                    assert cap(report) == cap(actual)
                    core = 0
                    for t in subsets(report):
                        if price(report, t) == cap(report):
                            core |= t
                    assert r[c | core | (actual ^ report)] == r[c | core]
                    for y in subsets(report ^ core):
                        fix = (b ^ s) | (report ^ y)
                        pool = s | y
                        lifted += 1
                        for x in bits(pool):
                            pred = fix | (pool & before[x])
                            if r[pred | x] > r[pred]:
                                assert x & win

        edges = [(x, y) for x, rows in hit.items() for y in bits(rows & g)]
        for mask in range(1 << len(edges)):
            known = dict.fromkeys(hit, 0)
            for i, (x, y) in enumerate(edges):
                if mask >> i & 1:
                    known[x] |= y
            for a in subsets(g):
                check_report(a, known)
    return cases, strict, lifted


if __name__ == '__main__':
    totals = [0]*3
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for order in permutations(bits((1 << n) - 1)):
                        counts = check(rank, basis, order)
                        totals = [a+b for a, b in zip(totals, counts)]
    print('reports, strict reports, lifted problems:', totals)
