"""Check the two-key witness against all settings of the other keys."""
from itertools import permutations, product
from random import Random


def witness(box, f):
    def gain(i, s):
        return f[s | 1 << i] - f[s]

    earlier = 0
    for x in sorted(range(len(box)), key=lambda i: box[i][0]):
        fixed = sum(1 << i for i in range(len(box)) if box[i][1] < box[x][0])
        if gain(x, fixed) > gain(x, earlier):
            for y in sorted(range(len(box)), key=lambda i: box[i][1]):
                if earlier >> y & 1 and not fixed >> y & 1:
                    if gain(x, fixed) > gain(x, fixed | 1 << y):
                        return x, y
                    fixed |= 1 << y
            raise AssertionError
        earlier |= 1 << x


def test(box, f):
    pair = witness(box, f)
    answers = {}
    for perm in permutations(range(len(box))):
        pos = {i: p for p, i in enumerate(perm)}
        if any(a > d and pos[i] < pos[j] for i, (a, _) in enumerate(box)
               for j, (_, d) in enumerate(box)):
            continue
        s, ans = 0, [0]*len(box)
        for i in perm:
            ans[i] = f[s | 1 << i] - f[s]
            s |= 1 << i
        answers[perm] = ans
    assert bool(pair) == (len(set(map(tuple, answers.values()))) > 1)
    if not pair:
        return 0
    x, y = pair
    # Each other key can be placed in any elementary gap within its interval.
    rest = set(range(len(box))) - set(pair)
    trials = 0
    for gaps in product(*(range(*box[i]) for i in rest)):
        # Only positions relative to the two endpoints of y matter.
        before = sum(1 << i for i, g in zip(rest, gaps) if g < box[y][0])
        after = sum(1 << i for i, g in zip(rest, gaps) if g < box[y][1]) | 1 << x
        assert f[before | 1 << y] - f[before] > f[after | 1 << y] - f[after]
        trials += 1
    return trials


def main():
    rng = Random(8426)
    n = 5
    trials = 0
    for _ in range(2000):
        endpoints = rng.sample(range(2*n), 2*n)
        box = [sorted(endpoints[2*i:2*i+2]) for i in range(n)]
        # Sums of restricted uniform ranks, including slack and isolated keys.
        rows = [(rng.randrange(1, 1 << n), rng.randrange(1, n)) for _ in range(rng.randrange(1, 6))]
        f = [sum(min(r, (s & mask).bit_count()) for mask, r in rows) for s in range(1 << n)]
        trials += test(box, f)
    print("checked 2000 boxes and", trials, "placements of remaining keys")


if __name__ == "__main__":
    main()
