"""Validate conflicts with different missing rows for each candidate."""
from itertools import combinations
from random import Random
from check_batch_updates import binary_bases


def capped(rows, order, limit):
    answers = {}
    for _ in range(limit):
        live = set().union(*(options for A, options in rows.items() if A not in answers))
        if not live:
            break
        head = min(live, key=order.index)
        for A, options in rows.items():
            if head in options:
                answers.setdefault(A, head)
    return answers


def test(rng, n):
    E = list(range(n))
    order = rng.sample(E, n)
    S = set(rng.sample(E, rng.randrange(1, n+1)))
    menu = binary_bases([rng.randrange(1 << (n//2)) for _ in E])
    K = rng.randrange(1, 4)
    bad = {A: set() for A in menu}
    lower = {A: {} for A in menu}
    upper = {A: {} for A in menu}
    live = set(menu)
    for x in E:
        for side, keys, goal in [(True, order, upper), (False, order[::-1], lower)]:
            rows = {A: {z for z in S if (z in A) != side and (A ^ {x,z}) in menu}
                    for A in menu if (x in A) == side}
            out = capped(rows, keys, K)
            for A, options in rows.items():
                if A in out:
                    assert out[A] == min(options, key=keys.index)
                    goal[A][x] = order.index(out[A])
                    if x in S and keys.index(out[A]) < keys.index(x):
                        live.discard(A)
                elif options:
                    bad[A].add(x)
    pairs = partial = useful = 0
    for A, B in combinations(live, 2):
        pairs += 1
        missing = bad[A] | bad[B]
        d = len(S & (A ^ B))
        partial += bool(missing)
        useful += bool(missing) and d > len(missing)
        clashes = sum(max(lower[A].get(x, -1), lower[B].get(x, -1)) >=
                      min(upper[A].get(x, n), upper[B].get(x, n)) for x in set(E)-S-missing)
        assert clashes + len(missing) >= d
    return pairs, partial, useful


if __name__ == '__main__':
    rng = Random(301)
    print('pairs, partial, positive partial bounds:',
          *map(sum, zip(*(test(rng, 8) for _ in range(1000)))))
