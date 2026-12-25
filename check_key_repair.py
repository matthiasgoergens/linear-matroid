"""Check repeated-key square repair against direct greedy on small matroids."""
from functools import lru_cache
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_label_square import subsets
from key_repair import horizontal, repair, square, vertical


def oracles(priority):
    return (lambda keys: sorted(keys, key=priority),
            lambda batch: [min(group, key=priority) for group in batch],
            lambda batch: [max(group, key=priority) for group in batch])


def exhaust(rank, labels, priority):
    key = labels.__getitem__
    ground = set(range(len(labels)))
    seq = sorted(ground, key=lambda i: (priority(key(i)), i))
    _, least, greatest = oracles(priority)
    count = 0
    for rows in subsets(ground):
        outside = ground-rows
        keys = frozenset(map(key, outside))

        @lru_cache(None)
        def corner(a, c):
            return scan(rank, rows-a, [i for i in seq if i in a or
                                       (i in outside and key(i) in c)])

        truth = corner(rows, keys)
        size = len(rows) + len(keys)
        error = len(truth ^ rows)
        charge = 0
        for s in subsets(rows):
            for t in subsets(keys):
                sampled = {i for i in outside if key(i) in t}
                f = corner(s, t)
                v = horizontal(rank, set(), rows, s, sampled, f, key, least)
                u = vertical(rank, rows-s, outside, t, f, key, greatest)
                assert v == {i for i in rows if i not in corner(s | {i}, t)}
                assert u == {x for x in keys if any(key(i) == x for i in
                                                    corner(s, t | {x}) & outside)}

                children = []
                def solve(frozen, pred, rest):
                    assert pred <= rows and rest <= outside
                    assert not frozen & (pred | rest)
                    ans = scan(rank, frozen, [i for i in seq if i in pred | rest])
                    children.append((len(pred) + len(set(map(key, rest))),
                                     len(ans-pred), len(pred-ans)))
                    return ans

                ans = square(rank, set(), rows, outside, s, t, key, least,
                             greatest, solve)
                assert ans == truth
                assert len(children) == 4
                assert sum(a for _, a, _ in children) == (
                    len(truth-rows) + len(corner(rows, t)-rows)) <= 2*len(truth-rows)
                assert sum(b for _, _, b in children) == (
                    len(rows-truth) + len(s-corner(s, keys))) <= 2*len(rows-truth)
                # p=1/8, joint denominator 8^size. Count a key once on the
                # outsider side, even when a row has the same key.
                charge += sum(n for n, _, _ in children) * 7**(size-len(s)-len(t))
                count += 1
        assert 4*charge <= (size + 64*error) * 8**size
    return count


def main():
    rng = Random(6883)
    count = 0
    for cols in ([0, 1, 1, 2, 3, 0], [1, 2, 4, 3, 5, 6]):
        count += exhaust(lambda a: len(greedy(cols, (), a)),
                         [1, 2, 1, 0, 2, 1], [2, 0, 1].__getitem__)
    print(f"{count} exhaustive prediction/sample squares passed")

    for case in range(1000):
        n = 8 if case % 2 else rng.randrange(33)
        cols = [rng.getrandbits(rng.randrange(1, 10)) for _ in range(n)]
        rank = vamos if case % 2 else lambda a: len(greedy(cols, (), a))
        labels = [rng.randrange(1 + 2*n//3) for _ in range(n)]
        key = labels.__getitem__
        priority = rng.sample(range(n+1), n+1).__getitem__
        ground = set(range(n))
        rows = {i for i in ground if rng.randrange(2)}
        assert repair(rank, ground, rows, key, *oracles(priority), rng) == scan(
            rank, set(), sorted(ground, key=lambda i: (priority(key(i)), i)))
    print("1000 recursive binary/Vamos cases passed")


if __name__ == '__main__':
    main()
