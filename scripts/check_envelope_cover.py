"""Check the external loss bill on all releases and fractional cancellation."""
from random import Random
from check_release_context import subsets, greedy, scan, vamos


def check(rank, order, bases, groups):
    E = frozenset(order)

    def solve(fixed, free):
        return scan(rank, fixed, [x for x in order if x in free])

    def predictions(B, J):
        external = (E-J)-B
        k = len(solve(B-J, (B & J) | external) & external)
        for S in subsets(E):
            g = solve(B-S, S)
            p = solve(B-(S & J), S & J)
            assert len(p-g) <= k
            assert len(p) == len(B & J & S)
        return k, solve(B-J, J)

    G = solve(frozenset(), E)
    errors = size = charge = 0
    for B, J in zip(bases, groups):
        k, p = predictions(B, J)
        errors += len(p ^ (G & J))
        size += len(p)
        charge += k
    assert all(sum(x in J for J in groups) == 2 for x in E)
    assert errors + size <= 2*len(G) + 2*charge


if __name__ == '__main__':
    rng = Random(90211)
    for i in range(120):
        if i % 2:
            rank = vamos
        else:
            cols = [1, 2, 4, 8]+[rng.randrange(16) for _ in range(4)]
            table = {a: len(greedy(cols, (), a)) for a in subsets(range(8))}
            rank = table.__getitem__
        seq = rng.sample(range(8), 8)
        groups = [frozenset(seq)-frozenset(seq[j::3]) for j in range(3)]
        bases = [frozenset(scan(rank, frozenset(), rng.sample(seq, 8))) for _ in groups]
        check(rank, rng.sample(seq, 8), bases, groups)
    print('120 half-integral covers, 92160 group/release tests')
