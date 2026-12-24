"""Reference check of REPAIR.md. Uses direct span tests, not fast set maxima."""
from random import Random
from check_boundary import greedy


def optimum(rank, order):
    seen = set()
    result = set()
    for x in order:
        if rank(seen | {x}) > len(result):
            result.add(x)
        seen.add(x)
    return result


def repair(rank, order, prediction, height, rng, parent_errors=None):
    ground = set(order)
    truth = optimum(rank, order)
    errors = len(truth - prediction), len(prediction - truth)
    if parent_errors is not None:
        assert all(x <= y for x, y in zip(errors, parent_errors))
    if not height:
        return truth
    denominator = 4 * 2 ** (2 ** (height - 1))

    def split(r, seq, b, solve):
        x = set(seq) - b
        sample = {i for i in x if not rng.randrange(denominator)}
        basis = solve(b | sample)
        kept = set()
        prefix = set()
        for i in seq:
            if i in x and r(prefix | {i}) > len(prefix):
                kept.add(i)
            if i in basis:
                prefix.add(i)
        assert kept & sample == basis - b
        return solve(b | kept)

    def solve_child(a):
        dual_prediction = a - prediction
        ra = rank(a)

        def dual(z):
            return len(z) + rank(a - z) - ra

        rev = [i for i in reversed(order) if i in a]

        def solve_grandchild(c):
            return repair(dual, [i for i in rev if i in c], dual_prediction,
                          height - 1, rng, errors[::-1])

        result = a - split(dual, rev, dual_prediction, solve_grandchild)
        assert result == optimum(rank, list(reversed(rev)))
        return result

    ans = split(rank, order, prediction, solve_child)
    assert ans == truth
    return ans


def check():
    rng = Random(601)
    for j in range(1000):
        n = rng.randrange(2, 34)
        dim = rng.randrange(n + 1)
        cols = [rng.getrandbits(dim) for _ in range(n)]
        order = rng.sample(range(n), n)
        b = [greedy(cols, (), rng.sample(order, n)),
             set(rng.sample(order, rng.randrange(n + 1))),
             greedy(cols, (), order)][j % 3]
        height = 0
        while 2 ** (2 ** height) < 2 * (n - 1).bit_length():
            height += 1
        ans = repair(lambda a: len(greedy(cols, (), a)), order, b, height, rng)
        assert ans == greedy(cols, (), order)
    print("1000 alternating repair runs passed")


if __name__ == "__main__":
    check()
