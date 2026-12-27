"""Check full-sample projection and accumulation of new exchange edges."""
from functools import lru_cache
from itertools import permutations, product
from random import Random


def audit(cols, q):
    n = len(cols)
    p = tuple(range(n))
    masks = range(1 << n)
    bits = [1 << i for i in p]

    @lru_cache(None)
    def scan(order, mask, contract=0):
        span = {0}
        for active in (contract, mask):
            result = 0
            for i in order:
                if active & bits[i] and cols[i] not in span:
                    result |= bits[i]
                    span |= {v ^ cols[i] for v in span}
        return result

    g = [scan(p, s) for s in masks]
    j = [scan(q, s) for s in masks]
    # For each sample, compute the graph by testing each replacement
    # directly for independence. Row v holds a mask of possible partners.
    graph = [[0]*n for _ in masks]
    for s in masks:
        for v in p:
            if bits[v] & j[s] & ~g[s]:
                for u in range(v):
                    swap = (g[s] ^ bits[u]) | bits[v]
                    if (bits[u] & g[s] & ~j[s] and q.index(v) < q.index(u)
                            and scan(p, swap) == swap):
                        graph[s][v] |= bits[u]

    draws = list(masks)
    Random(42).shuffle(draws)
    cuts = 0
    for sides in product(range(4), repeat=n):
        a, b, c = [sum(bits[i] for i in p if sides[i] == side)
                   for side in (1, 2, 3)]
        if not a or not b:
            continue
        cuts += 1
        rows = [v for v in p if bits[v] & b]
        history = [0]*n
        total_avoiding = total_loss_budget = 0
        for s in draws:
            fixed = c & s
            d = fixed | (g[s] & ~(a | c)) | (j[s] & ~(b | c))
            before = scan(q, b & s, fixed)
            after = scan(q, s, d)
            budget = (d ^ fixed).bit_count()
            assert not after & ~before
            assert (before ^ after).bit_count() <= budget
            new = avoiding = 0
            for v in rows:
                neighbours = graph[s][v] & a
                if after & bits[v]:
                    assert neighbours
                if before & bits[v] and not history[v] & s:
                    avoiding += 1
                new += (neighbours & ~history[v]).bit_count()
                history[v] |= neighbours
            assert avoiding <= budget + new
            total_avoiding += avoiding
            total_loss_budget += budget
        assert total_avoiding <= total_loss_budget + sum(h.bit_count() for h in history)
    return cuts * len(draws)


if __name__ == '__main__':
    count = cases = 0
    # Representatives under permuting the three nonzero binary 2-vectors.
    for cols in product(range(1, 4), repeat=4):
        if list(dict.fromkeys(cols)) != list(range(1, 1 + len(set(cols)))):
            continue
        for q in permutations(range(4)):
            cases += audit(cols, q)
            count += 1
    for cols in ([1, 3, 2, 6, 4, 5], [0, 1, 0, 2, 3, 4]):
        for q in (tuple(reversed(range(6))), (3, 1, 5, 0, 4, 2)):
            cases += audit(cols, q)
            count += 1
    print(f'{count} matrix/order pairs passed {cases} cut/sample checks.')
