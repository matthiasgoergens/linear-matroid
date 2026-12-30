"""Check structural releases and sharpness over all completions."""
from itertools import permutations, product
from random import Random
from check_release_screen import greedy, subsets


def check(cols, r, order):
    rows = frozenset(range(r))
    ground = frozenset(order)
    parts = subsets(rows)
    rank = {s: len(greedy(cols, order, set(), s)) for s in subsets(ground)}
    winners = greedy(cols, order, set(), ground)
    total = strict = 0
    for a in subsets(winners):
        ends = max((order.index(x) for x in a), default=-1) + 1
        c = frozenset(winners & set(order[:ends])) - a
        cut = min(rank[a | u] + rank[c | (rows-u)] - r for u in parts)
        worst = 0
        for h in parts:
            if len(h)+len(a) != r or rank[a | h] != r:
                continue
            loss = len(greedy(cols, order, h, ground) - a)
            upper = rank[h | c]-len(h)
            assert loss <= upper <= cut
            strict += loss < cut
            worst = max(worst, upper)
            total += 1
        assert worst == cut
    for perm in permutations(rows):
        releases = {s: rows-greedy(cols, perm, s, rows) for s in rank}
        for s, u in releases.items():
            assert len(u) == rank[s]
            assert all(u <= releases[s | {x}] for x in ground-s)
    return total, strict


if __name__ == '__main__':
    rng = Random(17)
    runs = []
    for r, count in [(2, 3), (3, 3)]:
        for more in product(range(2**r), repeat=count):
            cols = [1 << i for i in range(r)] + list(more)
            order = list(range(len(cols)))
            rng.shuffle(order)
            runs.append(check(cols, r, order))
    print(len(runs), 'instances,', sum(t for t, _ in runs), 'completions,',
          sum(s for _, s in runs), 'strict inequalities')
