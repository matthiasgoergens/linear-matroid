"""Exact joint height for coverage contexts and cap one."""
from functools import lru_cache
from itertools import product


def height(paid, universe):
    @lru_cache(None)
    def visit(prefix):
        # One context must contain the prefix and miss the next resource.
        choices = 0
        for p in paid:
            if prefix & ~p == 0:
                choices |= universe & ~p
        value = 0
        while choices:
            bit = choices & -choices
            choices ^= bit
            value = max(value, 1 + visit(prefix | bit))
        return value
    return visit(0)


def cube(m, e):
    n = 1 << m
    base = [x | ((n-1-x) << m) for x in range(n)]
    def extend(x, a):
        return x | a | (a << m)
    options = [a for a in range(n) if a.bit_count() <= e]
    universe = n*n-1
    target = m-e+1 if m > e else 0
    assert height([extend(x, (1<<e)-1) for x in base], universe) == target
    count = 0
    for paid in product(*[[extend(x, a) for a in options] for x in base]):
        assert height(paid, universe) >= target
        count += 1
    return count


if __name__ == '__main__':
    for m in range(1, 11):
        full = (1<<m)-1
        assert height([full ^ (1<<i) for i in range(m)], full) == m
        assert height([full], full) == 0
    print(sum(cube(m, e) for m in range(1, 4) for e in range(min(1, m)+1))
          + cube(2, 2), 'padding strategies passed')
