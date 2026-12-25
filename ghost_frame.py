"""Contraction solver for two named rows per outsider and a spanning row set.

Rows removed by pivoting outside the row set remain available as implicit
predecessors. These former rows have singleton supports. The reference
implementation scans fundamental circuits instead of batching set maxima.
"""
from functools import cmp_to_key


def solve(rank, B, supports, less, rng):
    """Return the minimum basis of B union the keys of supports.

    B spans but need not be independent. Each outsider x is spanned by
    the rows cheaper than x and the at most two rows in supports[x].
    The named rows may be redundant. Only less accesses the strict order.
    """
    B = set(B)
    hints = {x: set(t) for x, t in supports.items()}
    assert not B.intersection(hints) and rank(B) == rank(B.union(hints))
    assert all(t <= B and len(t) <= 2 for t in hints.values())

    def pivot(C, rows, privileged, named, scratch=False):
        """Contract one winner, updating all supports. C holds contractions."""
        r = rank(C | rows)
        h = len(rows) - (r - rank(C))
        incident = {b: set() for b in rows}
        for x, t in named.items():
            for b in t:
                incident[b].add(x)

        # In scratch calls all supports are singletons or empty, so the
        # first h+1 smallest groups can always be used together.
        V = set()
        blocked = set()
        for b in sorted(rows, key=lambda y: len(incident[y])):
            if b in blocked or (not scratch and len(incident[b]) > 64):
                continue
            V.add(b)
            for x in incident[b]:
                blocked.update(named[x])
            if len(V) == h + 1:
                break
        if len(V) < h + 1:
            # At high rank at least half the rows have degree <=64,
            # and each choice blocks at most 65 of those rows.
            assert not scratch and len(rows) <= 130 * (h + 1)
            return False
        for b in list(V):
            if rank(C | (rows - V) | {b}) < r:
                V.remove(b)
        base = C | (rows - V)
        assert rank(base) == r - 1
        candidates = V.union(*(incident[b] for b in V))
        live = [x for x in candidates if rank(base | {x}) == r]
        x = live[0]
        for y in live[1:]:
            if less(y, x):
                x = y

        if x in V:
            b, other = x, set()
        else:
            b, = named[x] & V
            other = named.pop(x) - {b}
        for y in incident[b] - {x}:
            named[y].remove(b)
            # Earlier incident labels lie in cl(base), so can drop b.
            # Later ones can substitute x's other endpoint after contraction.
            if other and less(x, y):
                named[y].update(other)
        if x != b:
            named[b] = other
        C.add(x)
        rows.remove(b)
        privileged.discard(x)
        return True

    def run(C, rows, privileged, named):
        # C, rows, privileged and named are owned by this call.
        chosen = set()
        while True:
            n = len(rows) + len(named)
            r = rank(C | rows) - rank(C)
            h = len(rows) - r
            if not r:
                return chosen
            if n <= 16*h:
                break
            if n > 16*r:
                # On a scratch copy solve just the privileged labels, then
                # preserve all their prefix spans with rows plus that answer.
                aux = {x: named[x].copy() for x in privileged - rows}
                fixed, work, pool = C.copy(), rows.copy(), privileged.copy()
                outsiders = list(named.keys() - privileged)
                for _ in range(r):
                    ok = pivot(fixed, work, pool, aux, scratch=True)
                    assert ok
                privileged = rows | (fixed - C)
                ghosts = privileged - rows
                sample = {x for x in outsiders if rng.getrandbits(1)}
                F = run(C.copy(), rows.copy(), privileged.copy(),
                        {x: named[x].copy() for x in ghosts | sample})
                kept = set()
                for x in outsiders:
                    if x in F or any(rank(C | (F - {b}) | {x}) == len(C) + r
                                     and less(x, b) for b in F):
                        kept.add(x)
                return chosen | run(C, rows, privileged,
                                    {x: named[x] for x in ghosts | kept})

            old = C.copy()
            if not pivot(C, rows, privileged, named):
                break
            chosen.update(C - old)

        # Only reached for n bounded in terms of the initial row nullity.
        order = sorted(rows.union(named), key=cmp_to_key(
            lambda x, y: 0 if x == y else (-1 if less(x, y) else 1)))
        for x in order:
            if rank(C | {x}) > rank(C):
                C.add(x)
                chosen.add(x)
        return chosen

    return run(set(), B, B.copy(), hints)


if __name__ == '__main__':
    from itertools import permutations
    from random import Random
    from check_batch_repair import scan, vamos
    from check_circuit_birth import binary

    rng = Random(919)

    def check(rank, rows, named, order):
        index = {x: i for i, x in enumerate(order)}
        got = solve(rank, rows, named, lambda x,y: index[x] < index[y], rng)
        assert got == scan(rank, set(), order), (rows, named, order, got)

    B = {0, 1, 2, 4}
    count = 0
    for order in permutations(range(8)):
        hints = {x: {b for b in B if order.index(x) < order.index(b)
                     and vamos(B - {b} | {x}) == 4} for x in set(order) - B}
        if all(len(t) <= 2 for t in hints.values()):
            check(vamos, B, hints, order)
            count += 1

    for n in (24, 56, 112):
        for _ in range(100):
            r = rng.randint(1, n//2)
            h = rng.randrange(1 + min(n//16-1, 4))
            B = set(range(r+h))
            cols = [1 << i for i in range(r)]
            cols.extend(rng.getrandbits(r) for _ in range(h))
            order = rng.sample(range(n), n)
            named = {}
            for x in range(r+h, n):
                t = set(rng.sample(range(r+h), min(2, r+h)))
                named[x] = t
                v = 0
                for b in B:
                    if (b in t or order.index(b) < order.index(x)) and rng.randrange(2):
                        v ^= cols[b]
                cols.append(v)
            check(binary(cols), B, named, order)
    print(f'{count} Vamos and 300 binary cases passed.')
