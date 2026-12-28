"""Small exhaustive checks for UPPER.md. Run with python3 scripts/check_upper.py."""
from itertools import combinations, product
from math import comb


def subsets(items, size):
    return map(frozenset, combinations(items, size))


def check_sample():
    # Enumerate all 2 x 4 binary representations, fixed priority by label.
    # Column permutations cover all strict orders. Rank is at most two.
    ground = frozenset(range(4))
    cases = 0
    for matrix in product(range(4), repeat=4):
        def span(items):
            space = {0}
            for x in items:
                space |= {v ^ matrix[x] for v in space}
            return space

        def heavier(items, x):
            return [y for y in items if y > x]

        def opt(items):
            return {x for x in items if matrix[x] not in span(heavier(items, x))}

        for t in range(4):
            outside = 0
            for S in subsets(ground, t):
                F = opt(S)
                U = {x for x in ground if matrix[x] not in span(heavier(F, x))}
                assert U & S == F
                assert opt(U) == opt(ground)
                outside += len(U - S)
                cases += 1
            assert outside == sum(len(opt(T)) for T in subsets(ground, t + 1))
            assert outside <= comb(4, t + 1) * len(opt(ground))
    return cases


def outcomes(items, cap, keys):
    # The final key of any survivor must be at least the largest
    # incoming key among the pops. Propagate these lower bounds.
    for kept in subsets(items, min(cap, len(items))):
        threshold = max((keys[x] for x in items - kept), default=-1)
        yield kept, {x: max(keys[x], threshold) for x in kept}


def check_tree():
    # Two child blocks of size three. Explore all survivor choices.
    ground = frozenset(range(6))
    cases = 0
    original = {x: x for x in ground}
    for left in subsets(ground, 3):
        right = ground - left
        for a, b in product(range(4), repeat=2):
            feasible = [S for S in subsets(ground, a + b)
                        if len(S & left) == a and len(S & right) == b]
            for cap in range(a + b + 1):
                exact = max((S for S in subsets(ground, cap)
                             if any(S <= T for T in feasible)),
                            key=lambda S: sum(2**x for x in S))
                for L, keysL in outcomes(left, a, original):
                    for R, keysR in outcomes(right, b, original):
                        for root, keys in outcomes(L | R, cap, keysL | keysR):
                            # Raising keys in earlier subtrees can only
                            # increase what must be marked at the root.
                            assert {x for x in root if keys[x] == x} <= exact
                            cases += 1
    return cases


if __name__ == "__main__":
    print("Sample cases:", check_sample())
    print("Tree cases:", check_tree())
