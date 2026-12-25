"""Exhaust both laminar families and legal release forests on tiny inputs."""
from functools import lru_cache
from itertools import combinations, product
from check_quota_schedule import binary, check


def partitions(mask):
    if not mask:
        yield ()
        return
    first = mask & -mask
    for sub in range(mask+1):
        if sub & first and sub & mask == sub:
            for rest in partitions(mask ^ sub):
                yield (sub,)+rest


@lru_cache(None)
def forests(n):
    out = []
    for parent in product(range(n), repeat=n):
        up = []
        for i in range(n):
            path = set()
            while i not in path:
                path.add(i)
                i = parent[i]
            if parent[i] != i:
                break
            up.append(path)
        else:
            out.append(up)
    return out


def minimum_run(r, rows):
    base = sum(r[f] for f in rows)
    best = sum(f.bit_count() for f in rows)
    for groups in product(*(partitions(f) for f in rows)):
        slots = sum(groups, ())
        rank = sum(r[f] for f in slots)
        if rank > best:
            continue
        for up in forests(len(slots)):
            if all(i in up[j] or j in up[i] or not a & b
                   for i, a in enumerate(slots) for j, b in enumerate(slots[:i])):
                best = min(best, rank + check(r, slots, up))
                if best == base:
                    return 0
    return best-base


def best_laminar(r, rows):
    e = len(r)-1

    @lru_cache(None)
    def solve(mask):
        if not mask & (mask-1):
            return {tuple(r[mask & f] for f in rows)}
        costs = set()
        for a in range(1, mask):
            if a & mask != a or a > (mask ^ a):
                continue
            for u, v in product(solve(a), solve(mask ^ a)):
                costs.add(tuple(min(r[mask], x+y) for x, y in zip(u, v)))
        return costs

    # Completing a laminar family to a binary tree only tightens it.
    return min(map(sum, solve(e))) - sum(r[f] for f in rows)


if __name__ == '__main__':
    tests = 0
    for cols in ([1, 1, 2, 2], [1, 2, 3, 4], [1, 2, 3, 3], [0, 1, 1, 1]):
        r = binary(cols)
        for k in (2, 3):
            for rows in combinations(range(1, 16), k):
                if sum(f.bit_count() for f in rows) <= 5:
                    assert minimum_run(r, rows) == best_laminar(r, rows), (cols, rows)
                    tests += 1
    assert minimum_run(binary([1, 1, 2, 2]), [3, 12]) == 0
    # Six releases, just beyond the exhaustive cap. Both rows share label 0.
    rows = (0b00111, 0b11001)
    # Splitting off the shared loop separates the two parallel pairs.
    r = binary([0, 1, 1, 2, 2])
    assert minimum_run(r, rows) == best_laminar(r, rows) == 0
    # Two lines through a point require the original, unsplit rank baseline.
    r = binary([1, 2, 3, 4, 5])
    assert minimum_run(r, rows) == best_laminar(r, rows) == 1
    tests += 2
    print(tests, 'laminar families passed')
