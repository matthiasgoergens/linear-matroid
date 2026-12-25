"""Exact worst-case comparison complexity of finding the minimum-weight
basis, for tiny matroids, by minimax over knowledge states.

A state is the set of weight orders still possible (a bitmask over the
n! permutations).  D(S) = 0 if all orders in S have the same optimal
basis, else 1 + min over pairs (a, b) of max(D(S | a<b), D(S | b<a)).

Also prints, for comparison, two quantities that need no search:
  info   = ceil(log2(number of distinct optimal bases))
  verify = the exact worst-case cost of *verifying* a given basis,
           maximised over bases (same minimax, yes/no output).

Run: uv run python explore_lower_exact.py
"""
import itertools
import math
import sys
from functools import lru_cache

sys.setrecursionlimit(100000)


def rank_fn_from_bases(n, bases):
    bases = [frozenset(b) for b in bases]

    def rank(A):
        A = frozenset(A)
        return max(len(A & b) for b in bases)

    return rank


def uniform(r, n):
    return [c for c in itertools.combinations(range(n), r)]


def graphic(edges, nverts):
    n = len(edges)
    r = None
    out = []

    def acyclic(sub):
        parent = list(range(nverts))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for i in sub:
            a, b = edges[i]
            ra, rb = find(a), find(b)
            if ra == rb:
                return False
            parent[ra] = rb
        return True

    for k in range(n, -1, -1):
        cs = [c for c in itertools.combinations(range(n), k) if acyclic(c)]
        if cs:
            return cs
    return [()]


def binary(cols):
    """Matroid of binary column vectors given as ints."""
    n = len(cols)

    def rk(sub):
        basis = []
        for i in sub:
            v = cols[i]
            for b in basis:
                v = min(v, v ^ b)
            if v:
                basis.append(v)
        return len(basis)

    r = rk(range(n))
    return [c for c in itertools.combinations(range(n), r) if rk(c) == r]


def direct_sum(b1, n1, b2):
    return [tuple(x) + tuple(y + n1 for y in z) for x in b1 for z in b2]


def analyse(name, n, bases):
    rank = rank_fn_from_bases(n, bases)
    perms = list(itertools.permutations(range(n)))
    # perm[i] = label at weight position i
    opt = []
    for p in perms:
        chosen = []
        for x in p:
            if rank(chosen + [x]) > len(chosen):
                chosen.append(x)
        opt.append(frozenset(chosen))
    pairs = list(itertools.combinations(range(n), 2))
    less = {}
    for a, b in pairs:
        m = 0
        for i, p in enumerate(perms):
            if p.index(a) < p.index(b):
                m |= 1 << i
        less[(a, b)] = m
    full = (1 << len(perms)) - 1

    def solve(label):
        # label[i]: output required for permutation i
        @lru_cache(maxsize=None)
        def D(S):
            first = None
            same = True
            T = S
            while T:
                low = T & (-T)
                i = low.bit_length() - 1
                if first is None:
                    first = label[i]
                elif label[i] != first:
                    same = False
                    break
                T ^= low
            if same:
                return 0
            best = 10 ** 9
            for pr in pairs:
                m = less[pr]
                s1 = S & m
                s2 = S & ~m
                if s1 == 0 or s2 == 0:
                    continue
                v1 = D(s1)
                if v1 + 1 >= best:
                    continue
                v2 = D(s2)
                v = 1 + max(v1, v2)
                if v < best:
                    best = v
            return best

        return D(full)

    find = solve(opt)
    distinct = sorted(set(opt), key=sorted)
    info = math.ceil(math.log2(len(distinct)))
    verify = 0
    seen_types = set()
    for b in distinct:
        v = solve([o == b for o in opt])
        verify = max(verify, v)
    print(f"{name:28s} n={n} rank={rank(range(n))} bases={len(distinct):3d} "
          f"info={info} verify={verify} find={find}")


def main():
    big = "--six" in sys.argv
    cases = []
    for n in (4, 5):
        for r in range(1, n):
            cases.append((f"U({r},{n})", n, uniform(r, n)))
    cases.append(("C4 + pendant (graphic)", 5,
                  graphic([(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)], 5)))
    cases.append(("K4 minus edge (graphic)", 5,
                  graphic([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], 4)))
    cases.append(("U(1,2)+U(1,3)", 5, direct_sum(uniform(1, 2), 2, uniform(1, 3))))
    cases.append(("U(1,2)+U(2,3)", 5, direct_sum(uniform(1, 2), 2, uniform(2, 3))))
    if big:
        for r in range(1, 6):
            cases.append((f"U({r},6)", 6, uniform(r, 6)))
        cases.append(("K4 (graphic)", 6,
                      graphic([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4)))
        cases.append(("binary [I3|110,011,111]", 6, binary([1, 2, 4, 3, 6, 7])))
        cases.append(("U(1,2)^3", 6, direct_sum(direct_sum(uniform(1, 2), 2, uniform(1, 2)), 4,
                                                 uniform(1, 2))))
        cases.append(("U(1,3)+U(2,3)", 6, direct_sum(uniform(1, 3), 3, uniform(2, 3))))
        cases.append(("U(2,4)+U(1,2)", 6, direct_sum(uniform(2, 4), 4, uniform(1, 2))))
    for c in cases:
        analyse(*c)


if __name__ == "__main__":
    main()
