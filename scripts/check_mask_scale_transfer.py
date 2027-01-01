"""Check crossing forecasts and every orientation in small tree layouts."""
from itertools import groupby, product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def cells(order, masks):
    def signature(x):
        return tuple(x in a for a in masks)
    ordered = sorted(order, key=lambda x: (-sum(signature(x)), signature(x)))
    return [list(g) for _, g in groupby(ordered, signature)]


def check(rank, order, masks, other, frozen, live, deleted):
    g = scan(rank, set(), order)
    assert g & set(live) == scan(rank, set(frozen), live)
    answers = []
    errors = []
    for family in (masks, other):
        before, answer, projected = set(), set(), set()
        for cell in cells(order, family):
            w = scan(rank, before, cell)
            answer |= w
            base = before | set(cell).intersection(frozen)
            projected |= scan(rank, base, [x for x in cell if x in live])
            before.update(cell)
        assert projected == answer & set(live)
        assert before == set(frozen + live + deleted)
        error = sum(rank(a)-len(a & g) for a in family)
        assert len(g ^ answer) <= 2*error
        answers.append(answer)
        errors.append(error)
    assert len(answers[0] ^ answers[1]) <= 2*sum(errors)


def main():
    rng = Random(23847)
    for j in range(2000):
        n = 8 if j % 2 else rng.randrange(4, 21)
        cols = [rng.randrange(2**(n//2)) for _ in range(n)]
        rank = vamos if j % 2 else lambda a: len(greedy(cols, (), a))
        order = rng.sample(range(n), n)
        a, b = sorted(rng.sample(range(n+1), 2))
        def random_family():
            return [{x for x in order if rng.randrange(2)} for _ in range(rng.randrange(9))]
        check(rank, order, random_family(), random_family(), order[:a], order[a:b], order[b:])
    print('2000 crossing systems with minors')
    n = 8
    ground = set(range(n))
    order = rng.sample(range(n), n)
    g = scan(vamos, set(), order)
    def depth(i):
        return (i+1).bit_length()-1
    def under(i, x):
        while x > i:
            x = (x-1)//2
        return x == i
    for directions in product([False, True], repeat=n-1):
        masks = [{x for x in ground if under(i, x) == side}
                 for i, side in enumerate(directions, 1)]
        for t in range(1, 6):
            misses = 0
            for u in range(t):
                chosen = [a for i, a in enumerate(masks, 1) if depth(i) % t == u]
                groups = cells(order, chosen)
                assert max(map(len, groups)) <= 2**t-1
                misses += len(g - scan(vamos, set(), sum(groups, [])))
            assert misses <= sum(vamos(a)-len(a & g) for a in masks)
    print('128 tree orientations at five spacings')


if __name__ == '__main__':
    main()
