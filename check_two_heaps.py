"""Compare full recursive transfers with the rank-scan and gate definitions."""
from random import Random
from two_heaps import W, D, Solver, cap, promote, meld, local, dual, contract


def rank(t, s):
    if not t.kids:
        return sum(x in s for x in t.items) if t.op == 'W' else 0
    if t.op == 'm':
        return sum(rank(z, s) for z in t.kids)
    r = rank(t.kids[0], s)
    if t.op == '-':
        return min(r, t.arg)
    return min(r+t.arg, sum(x in s for x in t.labels()))


def tree(rng, start, n, shape):
    if n == 1:
        return rng.choice((W, D))(start)
    if shape == 0:
        cut = n//2
    elif shape == 1:
        cut = rng.randrange(1, n)
    else:
        cut = min(n//2, rng.randrange(50, 180))
    z = meld(tree(rng, start, cut, shape), tree(rng, start+cut, n-cut, shape))
    if rng.randrange(3):
        z = cap(z, max(0, z.r-rng.randint(0, n//12+1)))
    if rng.randrange(3):
        z = promote(z, rng.randint(0, n//12+1))
    return z


def main():
    rng = Random(98723)
    for _ in range(300):
        n = rng.randint(1, 25)
        t = tree(rng, 0, n, 1)
        elts = set(range(n))
        c = {x for x in elts if rng.randrange(3) == 0}
        b = {x for x in elts-c if rng.randrange(2)}
        sub, rc = contract(t, c)
        assert rc == rank(t, c)
        assert rank(sub, b) == rank(t, b|c)-rc
        assert rank(dual(t), b) == len(b) + rank(t, elts-b)-t.r
        keys = rng.sample(range(n), n)
        prev = set()
        chosen = set()
        for x in sorted(elts, key=keys.__getitem__):
            prev.add(x)
            if rank(t, prev) > len(chosen):
                chosen.add(x)
        assert local(t, keys)[0] == chosen
    calls = flips = 0
    costs = []
    for n in (1025, 2051, 5103, 9237):
        for i in range(6):
            t = tree(rng, 0, n, i%3)
            if i >= 3:
                t = dual(t)
            keys = rng.sample(range(n), n)
            solver = Solver(lambda a, b: keys[a] < keys[b])
            assert solver.solve(t) == local(t, keys)[0]
            assert solver.comparisons <= 66*n
            costs.append(solver.comparisons/n)
            calls += solver.calls
            flips += solver.flips
    assert flips > 0
    print(f'300 rank checks, {len(costs)} full runs, {calls} calls, {flips} dualisations, '
          f'{min(costs):.2f} to {max(costs):.2f} comparisons per label')


if __name__ == '__main__':
    main()
