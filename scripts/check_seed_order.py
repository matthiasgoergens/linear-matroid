"""Exhaustively compare the seed, obstruction and local-order criteria."""
from itertools import permutations
from check_boundary import greedy
from check_local_signal import subsets


def check(cols):
    b, h = set(range(3)), set(range(3, 6))
    assert len(greedy(cols, (), h)) == 3
    tests = 0
    for a in subsets(b | h):
        choices = subsets(a)
        def paid(x, done):
            centre = b if x in h else h
            return bool(greedy(cols, (centre-a) | done, [x]))

        blocks = [r for r in choices if r and all(paid(x, a-r) for x in r)]
        table = set()
        for order in permutations(a):
            done = set()
            errors = set()
            for x in order:
                if paid(x, done):
                    errors.add(x)
                done.add(x)
            table.add(frozenset(errors))

        for seed in choices:
            done = set(seed)
            while True:
                more = {x for x in a-done if not paid(x, done)}
                if not more:
                    break
                done.update(more)
            assert (done == a) == all(seed & r for r in blocks) == any(
                errors <= seed for errors in table)
            tests += 1
    return tests


if __name__ == '__main__':
    count = 0
    for i in range(512):
        cols = [1, 2, 4, i & 7, (i >> 3) & 7, i >> 6]
        if len(greedy(cols, (), range(3, 6))) == 3:
            count += check(cols)
    print(count, 'neighbourhood and seed choices passed')
