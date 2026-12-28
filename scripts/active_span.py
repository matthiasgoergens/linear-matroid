"""Find a basis of true cells. Replace scans by efficient batched set
maxima for the theoretical comparison guarantee."""
from random import Random


def scan(queries, less):
    for items in queries:
        it = iter(items)
        best = next(it)
        for x in it:
            if less(best, x):
                best = x
        yield best


def learn(rows, cols, less, outside, insert, rng, maxima=scan):
    """outside(i,j) tests rank growth. insert(i,j) adds a true cell."""
    def solve(rs, cs, depth, transpose=False):
        if not rs or not cs:
            return
        if not depth:
            for i in rs:
                for j in cs:
                    if outside(i, j) and less(i, j):
                        insert(i, j)
            return

        def child(part):
            if transpose:
                solve(rs, part, depth - 1)
            else:
                solve(part, cs, depth, True)

        def cell(i, j):
            return (j, i) if transpose else (i, j)

        def before(i, j):
            return less(*cell(i, j))

        side, other = (cs, rs) if transpose else (rs, cs)
        sample, pending = [], []
        for i in side:
            (sample if rng.randrange(16) == 0 else pending).append(i)
        child(sample)
        n = max(len(rs), len(cs))
        while 16 * len(pending) > n:
            queries = {i: [j for j in other if outside(*cell(i, j))]
                       for i in pending}
            queries = {i: q for i, q in queries.items() if q}
            winners = list(maxima(queries.values(), before))
            pending = []
            for i, j in zip(queries, winners, strict=True):
                if before(i, j):
                    if outside(*cell(i, j)):
                        insert(*cell(i, j))
                    pending.append(i)
        child(pending)

    solve(rows, cols, 2 * max(len(rows), len(cols)).bit_length())


def binary_span(n, vector, less, rng):
    from binary_flag_masks import reduce_row
    pivots = {}

    def residual(i, j):
        return reduce_row(vector(i, j), pivots)

    def insert(i, j):
        v = residual(i, j)
        pivots[v.bit_length() - 1] = v

    learn(range(n), range(n), less, residual, insert, rng)
    return pivots


if __name__ == '__main__':
    from binary_flag_masks import echelon, reduce_row
    rng = Random(7)
    for n in (0, 1, 4, 16, 35, 70):
        for _ in range(30):
            d = rng.choice([1, n, 3*n])
            rows = [[rng.getrandbits(d) if rng.randrange(4) else 0
                     for _ in range(n)] for _ in range(n)]
            key = rng.sample(range(n), n)
            got = binary_span(n, lambda i,j: rows[i][j],
                              lambda i,j: key[i] < key[j], rng)
            full = echelon(rows[i][j] for i in range(n) for j in range(n)
                           if key[i] < key[j])
            assert len(got) == len(full)
            assert all(not reduce_row(v, got) for v in full.values())
    print("180 random comparison matrices passed.")
