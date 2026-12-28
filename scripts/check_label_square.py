"""Exhaustive square checks for repeated-label GF(2) matroid repair."""
from itertools import combinations
from random import Random

from check_boundary import greedy


def subsets(items):
    items = tuple(items)
    for mask in range(1 << len(items)):
        yield frozenset(items[i] for i in range(len(items)) if mask >> i & 1)


def run_case(columns, weights, basis, rng):
    basis = frozenset(basis)
    E = set(range(len(columns)))
    X = E - basis
    keys = tuple(dict.fromkeys(weights[i] for i in sorted(X)))
    all_keys = frozenset(keys)
    order_key = lambda i: (weights[i], i)
    G = greedy(columns, (), sorted(E, key=order_key))
    gap = len(G - basis)

    def F(A, C):
        contracted = basis - set(A)
        candidates = set(A) | {i for i in X if weights[i] in C}
        return greedy(columns, contracted, sorted(candidates, key=order_key))

    def vertical(A, T):
        return {x for x in keys
                if any(i in F(A, T | {x}) for i in X if weights[i] == x)}

    def vertical_rank(A, T, x):
        for i in X:
            if weights[i] != x:
                continue
            # Rows before this occurrence in the ordered candidate sequence:
            # all earlier A rows, strictly cheaper sampled outsider labels,
            # and earlier-ID occurrences of this same label.
            earlier = basis - set(A)
            earlier |= {j for j in A if order_key(j) < order_key(i)}
            earlier |= {j for j in X if weights[j] in T and
                        order_key(j) < order_key(i)}
            before = len(greedy(columns, (), earlier))
            after = len(greedy(columns, (), earlier | {i}))
            if after > before:
                return True
        return False

    def horizontal(S, C):
        return {i for i in basis if i not in F(S | {i}, C)}

    def horizontal_min_augmenting(S, C):
        kept = set(S) - F(S, C)
        for i in basis - set(S):
            contracted = basis - (set(S) | {i})
            candidates = set(S) | {i} | {j for j in X if weights[j] in C}
            fixed = contracted | F(S, C)
            replacements = {j for j in candidates
                            if len(greedy(columns, (), fixed | {j})) > len(fixed)}
            assert i in replacements
            if min(replacements, key=order_key) != i:
                kept.add(i)
        return kept

    Ss, Ts = list(subsets(basis)), list(subsets(keys))
    # Cache all four corners of the square.
    corners = {(A, T): F(A, T) for A in Ss + [basis] for T in Ts + [all_keys]}
    for S in Ss:
        for T in Ts:
            fst = corners[S, T]
            fsa = corners[S, all_keys]
            fbt = corners[basis, T]
            fba = corners[basis, all_keys]
            vs, vb = vertical(S, T), vertical(basis, T)
            assert {weights[i] for i in fsa - fst if i in X} <= vs
            assert {weights[i] for i in fba - fbt if i in X} <= vb
            for x in keys:
                assert (x in vs) == vertical_rank(S, T, x), (columns, weights, basis, S, T, x)
                assert (x in vb) == vertical_rank(basis, T, x), (columns, weights, basis, T, x)
            hs, ha = horizontal(S, T), horizontal(S, all_keys)
            assert hs == horizontal_min_augmenting(S, T)
            assert ha == horizontal_min_augmenting(S, all_keys)
            assert basis - fbt <= hs
            assert basis - fba <= ha

    # For p=1/2, enumerate every sample exactly. Condition on the fixed
    # opposite corner parameter and bound expected survivor counts.
    for A in Ss + [basis]:
        total = sum(len(vertical(A, T)) for T in Ts)
        assert total <= 2 * gap * len(Ts), ("vertical expectation", gap, A, total, len(Ts))
    for C in Ts + [all_keys]:
        total = sum(len(horizontal(S, C)) for S in Ss)
        assert total <= 2 * gap * len(Ss), ("horizontal expectation", gap, C, total, len(Ss))
    # Exact p=1/8 expectation bounds, with each subset weighted by
    # 1^|sample| * 7^(universe-size-|sample|).
    for A in Ss + [basis]:
        total = sum(len(vertical(A, T)) * 7 ** (len(keys) - len(T)) for T in Ts)
        assert total <= 8 * gap * 8 ** len(keys), ("vertical p=1/8", gap, A, total)
    for C in Ts + [all_keys]:
        total = sum(len(horizontal(S, C)) * 7 ** (len(basis) - len(S)) for S in Ss)
        assert total <= 8 * gap * 8 ** len(basis), ("horizontal p=1/8", gap, C, total)
    return len(Ss) * len(Ts)


def random_basis(columns, rng):
    order = list(range(len(columns)))
    rng.shuffle(order)
    return greedy(columns, (), order)


def main():
    rng = Random(870132)
    checks = cases = 0
    # Deliberately includes loops, parallel columns, repeated labels, and
    # interleaved occurrence IDs in the weight order.
    examples = [
        ([0, 1, 1, 2, 3, 0, 2], [2, 0, 2, 1, 0, 1, 2]),
        ([1, 2, 3, 3, 4, 5, 0, 6], [1, 2, 1, 0, 2, 0, 1, 2]),
        ([1, 1, 2, 4, 7, 0, 3], [0, 2, 0, 1, 2, 1, 0]),
    ]
    for columns, weights in examples:
        for _ in range(8):
            checks += run_case(columns, weights, random_basis(columns, rng), rng)
            cases += 1
    for _ in range(160):
        dimension = rng.randrange(1, 5)
        m = rng.randrange(1, 9)
        columns = [rng.randrange(1 << dimension) for _ in range(m)]
        weights = [rng.randrange(4) for _ in range(m)]
        checks += run_case(columns, weights, random_basis(columns, rng), rng)
        cases += 1
    print(f"passed {cases} binary matroids and {checks} exhaustive S,T squares")


if __name__ == "__main__":
    main()
