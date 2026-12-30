"""Enumerate all sample coins and retry lengths for a truncated child.
Only the grandchildren here are exact greedy solves."""
from fractions import Fraction as F
from random import Random
from check_release_screen import subsets
from check_batch_compression import greedy, insert


def check(cols, order, q, limit):
    t = set(range(3))
    v = set(order)-t
    cheap = {x: t.intersection(order[:order.index(x)]) for x in v}
    lhs = [F(0)]*limit
    rhs = [F(0)]*limit

    def miss(y, seeds):
        basis = {}
        for x in seeds | cheap[y]:
            insert(basis, cols[x])
        return insert(basis, cols[y])

    def outcomes(items):
        for a in subsets(items):
            yield a, q**len(a)*(1-q)**(len(items)-len(a))

    def run(s, contracted, history, mass):
        i = len(history)
        active = s-contracted
        g = greedy(cols, order, contracted, t | active) & active
        for a, p in outcomes(active):
            h = greedy(cols, order, contracted, t | a) & a
            failures = {x for x in active if miss(x, contracted | h)}
            path = history + [(contracted, h)]
            fresh = g & failures
            for d, k in history:
                fresh = {x for x in fresh if not miss(x, d | k)}
            rhs[i] += mass*p*len(fresh)*(1-q)/q/(1-q)**(i+1)
            stop = F(1) if i+1 == limit else F(1, 2)
            seeds = contracted | failures | h
            for y in v-s:
                if not miss(y, seeds):
                    continue
                j = next(j for j, (d, k) in enumerate(path) if miss(y, d | k))
                d = path[j][0]
                assert y in greedy(cols, order, d, t | s | {y})
                lhs[j] += mass*p*stop
            if stop < 1:
                run(s, contracted | failures, path, mass*p*(1-stop))

    for s, p in outcomes(v):
        run(s, set(), [], p)
    assert all(x <= y for x, y in zip(lhs, rhs)), (lhs, rhs)
    return lhs


if __name__ == '__main__':
    rng = Random(7350)
    results = [check([1, 2, 4] + [rng.randrange(8) for _ in range(3)],
                     rng.sample(range(6), 6), q, 3)
               for q in (F(1, 3), F(1, 2)) for _ in range(50)]
    results.append(check([1, 2, 4, 1, 3, 1], [3, 1, 4, 5, 0, 2], F(1, 3), 3))
    print('101 instances with all coin outcomes. Positive masses by first failure:',
          [sum(x > 0 for x in col) for col in zip(*results)])
    assert all(any(col) for col in zip(*results))
