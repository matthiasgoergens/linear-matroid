"""Check nested permissions against direct rank greedy. No comparison timing."""
from collections import Counter
from itertools import product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy

rng = Random(9123)
stats = Counter()


def check(rank, n):
    E = set(range(n))
    order = rng.sample(range(n), n)
    dual = lambda s: len(s) + rank(E-s) - rank(E)

    def solve(r, k, a, seq):
        return scan(r, k, [i for i in seq if i in a])

    def visit(U, C, D):
        B = scan(rank, set(), rng.sample(order, n))
        C = C | (B-U)
        D = D | (E-B-U)
        delta = rank(C)+dual(D)-len(E-U)
        cap = rank(E-U)+dual(E-U)-len(E-U)
        assert 0 <= delta <= cap

        def ends(seq, c=C, d=D):
            low = solve(rank, c, E-c, seq)
            anti = solve(dual, d, E-d, reversed(seq))
            return low & U, U-anti, len(low-U)+len(anti-U)

        l, h, t = ends(order)
        gap = len(h-l)
        assert l <= h and gap == delta+t
        for first, last, target in [(C-D, D-C, delta), (D-C, C-D, cap)]:
            a, b, _ = ends(sorted(first)+sorted(U | (C & D))+sorted(last))
            assert len(b-a) == target
        a, b, _ = ends(order, B-U, E-B-U)
        assert l <= a <= b <= h and gap <= len(b-a)+delta
        if len(U) > 1:
            left = set(rng.sample(sorted(U), rng.randrange(1, len(U))))
            kids = [visit(V, C, D) for V in (left, U-left)]
            yes = set.union(*(x for x, _ in kids))
            no = set.union(*(y for _, y in kids))
        else:
            yes, no = set(), set()
        live = U-yes-no

        def endpoint(r, k, fixed, seq):
            ext = E-U-k
            basis = solve(r, k, U, sorted(U))
            assert len(basis) == r(E)-r(k)
            short = solve(r, k, basis | ext, seq)-U
            got = fixed | solve(r, k | fixed, live | short, seq)
            assert got == solve(r, k, E-k, seq)
            return got & U, len(short)

        low, s = endpoint(rank, C, yes, order)
        anti, z = endpoint(dual, D, no, order[::-1])
        assert low == l and anti == U-h and t <= s+z <= cap-delta
        for bits in product([False, True], repeat=len(C & D)):
            k = (C-D) | {x for x, bit in zip(sorted(C & D), bits) if bit}
            actual = solve(rank, k, U, order)
            assert actual == l | solve(rank, k | l, h-l, order)
            stats['queries'] += 1
            stats['dependent'] += rank(k) < len(k)
        stats['mixed'] += delta > 0 and t > 0
        return l, U-h

    visit(E, set(), set())


if __name__ == '__main__':
    for _ in range(80):
        cols = [rng.randrange(16) for _ in range(8)]
        check(lambda s: len(greedy(cols, (), s)), 8)
        check(vamos, 8)
    assert stats['dependent'] and stats['mixed']
    print(stats)
