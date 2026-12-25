"""Exhaustive check of the pinning lemma of SEAL_LEVELS.md, Section 3.

Matroid: N copies of the uniform matroid U(k, K) plus one free element e
(the free extension of the direct sum, which is connected).  For every
basis A and every partition into blocks passing the structural tests of
SEAL.md Section 4 at threshold a < K-1 we verify that every gadget,
except at most one when e belongs to A, contains an exchange of A whose
two ends lie in different blocks.  A negative control at a = K-1 shows
that the test can fail.
"""
from itertools import combinations
import sys


def make(N, k, K):
    n = N*K + 1
    e = n - 1
    gadgets = [frozenset(range(i*K, (i+1)*K)) for i in range(N)]
    full = N*k

    def rank(S):
        S = set(S)
        r = sum(min(k, len(S & g)) for g in gadgets)
        return r + 1 if e in S and r < full else r
    return n, e, gadgets, rank, full


def components(V, adj):
    V, out = set(V), []
    while V:
        stack, comp = [V.pop()], set()
        while stack:
            x = stack.pop()
            comp.add(x)
            for y in adj[x] & V:
                V.discard(y)
                stack.append(y)
        out.append(comp)
    return out


def check(N, k, K, a):
    n, e, gadgets, rank, full = make(N, k, K)
    ground = range(n)
    plans = unsplit_total = worst = 0
    covers = {}
    for A in combinations(ground, full):
        if rank(A) != full:
            continue
        A = set(A)
        adj = {x: set() for x in ground}
        arcs = []
        for b in A:
            for y in set(ground) - A:
                if rank((A - {b}) | {y}) == full:
                    adj[b].add(y)
                    adj[y].add(b)
                    arcs.append((b, y))
        # Blocks that pass the size tests for at least one trigger option.
        valid = {}
        for size in range(1, n+1):
            for U in combinations(ground, size):
                Us = set(U)
                ok = size <= a or any(
                    all(len(c) <= a for c in components(Us - {y}, adj))
                    for y in Us - A)
                if ok:
                    valid.setdefault(U[0], []).append(frozenset(U))

        def extend(rest, blocks):
            nonlocal plans, unsplit_total, worst
            if not rest:
                where = {x: i for i, U in enumerate(blocks) for x in U}
                cross = {(where[b], where[y]) for b, y in arcs if where[b] != where[y]}
                # The block order must make every crossing exchange go forward.
                indeg = {i: 0 for i in range(len(blocks))}
                for _, j in cross:
                    indeg[j] += 1
                ready = [i for i in indeg if not indeg[i]]
                seen = 0
                while ready:
                    i = ready.pop()
                    seen += 1
                    for u, v in cross:
                        if u == i:
                            indeg[v] -= 1
                            if not indeg[v]:
                                ready.append(v)
                if seen < len(blocks):
                    return
                # A triggered block is one above the terminal size; count them.
                if sum(len(U) > a for U in blocks)*(a+1) > n:
                    return
                plans += 1
                unsplit = 0
                for g in gadgets:
                    inner = [(b, y) for b, y in arcs
                             if b in g and y in g and where[b] != where[y]]
                    # fewest labels of g meeting every crossing exchange inside g
                    cover = next(d for d in range(K+1) for Z in combinations(sorted(g), d)
                                 if all(b in Z or y in Z for b, y in inner))
                    unsplit += cover == 0
                    special = len(A & g) < k        # the one gadget hit when e is in A
                    if not special and a <= K-2:
                        need = max(1, min(k-1, K-a-1) if K == 2*k else 1)
                        assert cover >= need, (A, blocks, g)
                    covers[cover] = covers.get(cover, 0) + (not special)
                unsplit_total += unsplit > 0
                worst = max(worst, unsplit)
                assert a >= K-1 or unsplit <= (e in A), (A, blocks)
                return
            first = min(rest)
            for U in valid.get(first, ()):
                if U <= rest:
                    extend(rest - U, blocks + [U])

        extend(frozenset(ground), [])
    print(f'N={N} U({k},{K}) a={a}: {plans} plans, {unsplit_total} with an unsplit gadget,'
          f' most unsplit gadgets in one plan {worst};'
          f' cover sizes of ordinary gadgets {dict(sorted(covers.items()))}')
    return worst


def local(k, a):
    """One gadget U(k, 2k) with its complete bipartite exchange graph.

    Enumerate every way blocks can meet the gadget: a partition of its 2k
    labels into traces, each trace either below the terminal size, or
    triggered from outside the gadget, or triggered by one of its own
    outsiders.  The size test on the trace is necessary for the size test
    on the block.  Check the cover bound min(k-1, 2k-a-1).
    """
    K = 2*k
    win, out = set(range(k)), set(range(k, K))
    need = min(k-1, K-a-1)

    def comps_ok(V):
        V = set(V)
        if V & win and V & out:
            return len(V) <= a          # connected
        return a >= 1 or not V          # isolated vertices

    def traces(rest):
        if not rest:
            yield []
            return
        first = min(rest)
        others = sorted(rest - {first})
        for d in range(len(others)+1):
            for extra in combinations(others, d):
                U = {first, *extra}
                if len(U) <= a or comps_ok(U) or any(comps_ok(U - {y}) for y in U & out):
                    for tail in traces(rest - U):
                        yield [U] + tail

    count = least = 0
    least = K
    for blocks in traces(set(range(K))):
        where = {x: i for i, U in enumerate(blocks) for x in U}
        inner = [(b, y) for b in win for y in out if where[b] != where[y]]
        cover = next(d for d in range(K+1) for Z in combinations(range(K), d)
                     if all(b in Z or y in Z for b, y in inner))
        assert cover >= need, blocks
        least = min(least, cover)
        count += 1
    print(f'local U({k},{K}) a={a}: {count} trace partitions, least cover {least}, bound {need}')


if __name__ == '__main__':
    for k, a in [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)]:
        local(k, a)
    cases = [(2, 1, 3, 1), (2, 2, 4, 1), (2, 2, 4, 2), (3, 1, 3, 1)]
    if len(sys.argv) > 1:
        cases = cases[:int(sys.argv[1])]
    for N, k, K, a in cases:
        assert check(N, k, K, a) <= 1
    # Negative controls: at a = K-1 a gadget can stay whole.
    assert check(2, 1, 3, 2) == 2
    print('pinning lemma verified on all cases; control fails as expected')
