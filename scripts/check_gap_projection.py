"""Check restricted scans, local projections, and credits over binary examples."""
from itertools import permutations
from random import Random

from check_gap_capacity import subsets


def check(rng):
    bags, cols = [], []
    for i in range(rng.randint(3, 5)):
        first = len(cols)
        cols.extend(rng.randrange(16) for _ in range(rng.randint(1, 3)))
        bags.append(tuple(range(first, len(cols))))
    owner = [i for i, bag in enumerate(bags) for _ in bag]

    def solve(seq):
        span = {0}
        ans = set()
        for x in seq:
            if cols[x] not in span:
                ans.add(x)
                span |= {v ^ cols[x] for v in span}
        return ans

    W = solve(range(len(cols)))
    cases = tests = paid = strict = 0
    for perm in permutations(range(len(bags))):
        order = [x for i in perm for x in bags[i]]
        G = solve(order)
        if G == W:
            continue
        cases += 1
        pieces = [rng.sample(sorted(W), rng.randint(1, len(W))) for _ in range(2)]
        pieces += [[x] for x in W - set().union(*pieces)]

        def local(Q, allowed):
            forced = W - Q
            return solve([*forced, *(z for z in order if z in Q or z in allowed)]) - forced

        full = [local(set(row), set(order) - W) for row in pieces]
        fixed = set().union(*full)
        assert fixed <= G
        C = fixed - W
        paid += len(C)
        rest = G - W - C
        Y = {min(y for y in rest if owner[y] == i) for i in {owner[z] for z in rest}}
        for B in subsets(C):
            incoming = B | Y
            X = W - solve(z for z in order if z in W or z in incoming)
            assert X <= W - G and len(X) == len(B) + len(Y)
            bill = 0
            for row, answers in zip(pieces, full):
                Q = set(row)
                winners = local(Q, incoming)
                assert len(X & Q) <= len(winners - W) <= len(answers - W)
                bill += len(winners - W)
                strict += len(winners - W) < len(answers - W)
                tests += 1
            assert len(Y) <= bill - len(B)
    return cases, tests, paid, strict


if __name__ == "__main__":
    rng = Random(63821)
    print("cases, local checks, credited labels, smaller local counts:",
          *map(sum, zip(*(check(rng) for _ in range(160)))))
