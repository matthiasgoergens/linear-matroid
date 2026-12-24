"""Offline batch recursion checked with a sorting oracle on binary minors.
The volume bound counts oracle inputs, not comparisons inside this oracle.
"""
from random import Random
from check_boundary import greedy


def solve(columns, basis, batches, cost):
    answers = []
    volume = 0

    def opt(contracted, free):
        nonlocal volume
        volume += len(free)
        return greedy(columns, contracted, sorted(free, key=cost.__getitem__))

    def visit(groups, old, frozen):
        moving = set().union(*groups)
        if len(groups) == 1:
            answers.append(frozen | opt(frozen, old | moving))
            return
        possible = opt(frozen, old)
        forced = opt(frozen | moving, old)
        assert forced <= possible
        live = possible - forced
        assert len(live) <= len(moving)
        left = set()
        for i, group in enumerate(groups):
            if 2*(len(left)+len(group)) >= len(moving):
                break
            left.update(group)
        right = moving - group - left
        common = frozen | forced
        if left:
            visit(groups[:i], live, common | ((group | right) & basis))
        visit([group], live | left, common | (right & basis))
        if right:
            visit(groups[i+1:], live | left | group, common)

    visit(batches, set(), set())
    return answers, volume


def check():
    rng = Random(37)
    for _ in range(3000):
        n = rng.randrange(1, 65)
        r = rng.randrange(n+1)
        cols = [rng.getrandbits(r) for _ in range(n)]
        ids = list(range(n))
        basis = greedy(cols, (), ids)
        cost = rng.sample(ids, n)
        rng.shuffle(ids)
        groups = []
        for x in ids:
            if not groups or rng.randrange(2):
                groups.append(set())
            groups[-1].add(x)
        answers, volume = solve(cols, basis, groups, cost)
        free = set()
        for batch, ans in zip(groups, answers, strict=True):
            free.update(batch)
            locked = basis - free
            assert ans == locked | greedy(cols, locked, sorted(free, key=cost.__getitem__))
        assert volume <= n + 12*sum(len(g)*((n//len(g)).bit_length()) for g in groups)
    print('3000 binary instances passed')


if __name__ == '__main__':
    check()
