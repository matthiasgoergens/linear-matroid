"""One multiplier of the target pairs suffices for testing auxiliary requests."""
from itertools import product
from random import Random

from check_boundary import greedy


def check(k, rng):
    points = list(product(range(3), repeat=k))
    r = len(points)
    targets = set(range(2*r))
    aux = set(range(2*r, 5*r))
    E = targets | aux
    a = rng.randrange(1, 5*r)
    B = set(rng.sample(sorted(E), a))
    columns = [rng.randrange(1 << a) for _ in E]
    for i, x in enumerate(sorted(B)):
        columns[x] = 1 << i

    def rank(A):
        return len(greedy(columns, (), A))

    def dual(A):
        return len(A) + rank(E-A) - a

    early = [{2*r + 3*i + (-sum(x*y for x, y in zip(s, d))) % 3
              for i, s in enumerate(points)} for d in points]
    widths = [rank(A | targets)-len(A & B) for A in early]
    for A, w in zip(early, widths):
        C = (aux-A)-B
        cost = rank(A | (targets-B) | (B & (aux-A))) - len(B & aux)
        assert dual(C | (targets & B))-len(C) == cost <= w
    widths = [min(w, dual((aux-A) | targets)-len((aux-A)-B))
              for A, w in zip(early, widths)]
    K = rng.choice(widths)
    good = [i for i, w in enumerate(widths) if w <= K]
    pad = [rng.randrange(4) for _ in targets]
    cheap = {x for x in targets if pad[x] == 0}
    dear = {x for x in targets if pad[x] == 3}
    mid = targets-cheap-dear
    cap = rng.randrange(4)

    def mark(f, rows, sets, sample):
        C = rows.intersection(*(sets[i] for i in good))
        X = targets-rows
        assert f(C | X)-len(C) <= K*(1+k+k*(k+1)//2)
        for i in good:
            U = rows & sets[i]
            assert f(U | X)-len(U) <= K
        P = C | (sample & X)
        return {x for x in mid & X if f(P | {x}) > f(P)}

    marked = mark(rank, B, early, cheap) | mark(dual, E-B, [aux-A for A in early], dear)
    flips = 0
    for i in good:
        d = points[i]
        pairs = [(x, r + points.index(tuple((u+v) % 3 for u, v in zip(s, d))))
                 for x, s in enumerate(points)]
        blocks = [tuple(x for x in p if x in mid) for p in pairs]
        left = sorted(early[i]) + sorted(cheap)
        right = sorted(dear) + sorted(aux-early[i])

        def report(order):
            G = greedy(columns, (), order)
            W = [x for x in order if x in G-B]
            L = [x for x in reversed(order) if x in B-G]
            assert (set(W+L) & mid) <= marked
            return len(W) > cap, W[:cap+1], L[:cap+1]

        table = {}
        for seq in product(*[(p, p[::-1]) if len(p) == 2 else (p,) for p in blocks]):
            out = report(left + [x for p in seq for x in p] + right)
            for j, p in enumerate(seq):
                other = seq[:j] + (p[::-1],) + seq[j+1:]
                if other in table and table[other] != out:
                    assert set(p) <= marked
                    flips += 1
            table[seq] = out
    return flips


if __name__ == '__main__':
    rng = Random(4062)
    print(sum(check(k, rng) for k in (1, 2) for _ in range(500)),
          'report-changing flips in 1000 padded queries')
