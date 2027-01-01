"""Test exact release merges and compare with every hidden partition."""
from functools import cache
from random import Random


def partitions(n):
    if not n:
        yield ()
        return
    x = frozenset([n - 1])
    for p in partitions(n - 1):
        yield p + (x,)
        for j, a in enumerate(p):
            yield p[:j] + (a | x,) + p[j+1:]


def instance(r, cols, order):
    rows = frozenset(range(r))

    def scan(pre):
        span, chosen = {0}, set()
        for x in [*pre, *order]:
            if cols[x] not in span:
                chosen.add(x)
                span |= {y ^ cols[x] for y in span}
        return frozenset(chosen - set(pre))

    @cache
    def answer(part):
        return scan(rows - part)

    @cache
    def run(parent, cap, rounds):
        parts = [frozenset([x]) for x in parent]
        known = set().union(*map(answer, parts))
        sizes = [len(known)]
        for _ in range(rounds):
            todo, result = parts[:], []
            while todo:
                group = [todo.pop()]
                for x in group:
                    for y in todo[:]:
                        if answer(x) & answer(y):
                            group.append(y)
                            todo.remove(y)
                merged = frozenset().union(*group)
                force = frozenset().union(*map(answer, group))
                cost = len(merged) - len(force)
                if cost <= cap:
                    pre = (rows - merged) | force
                    assert scan(pre) == answer(merged) - force
                    assert len(scan(pre)) == cost
                    result.append(merged)
                else:
                    result.extend(group)
            parts = result
            new = set().union(*map(answer, parts))
            assert known <= new <= answer(parent)
            sizes.append(len(new))
            known = new
        return tuple(sizes)

    return rows, answer, run


def main():
    rng = Random(703)
    cases = positive = 0
    for r in range(3, 8):
        for _ in range(9):
            cols = [1 << j for j in range(r)] + [rng.randrange(1, 2**r) for _ in range(r)]
            order = list(range(2*r))
            rng.shuffle(order)
            rows, answer, run = instance(r, cols, order)
            for p in partitions(r):
                e = r - len(set().union(*map(answer, p)))
                for cap in (1, 2, 4):
                    local = [run(a, cap, 4) for a in p]
                    global_sizes = run(rows, cap, 4)
                    penalty = 0
                    for j in range(4):
                        gains = sorted((v[j+1] - v[j] for v in local), reverse=True)
                        penalty += sum(gains[:(j+2)*e])
                        missing = sum(len(a) - v[j+1] for a, v in zip(p, local))
                        assert r - global_sizes[j+1] <= e + missing + penalty
                        cases += 1
                        positive += r - global_sizes[j+1] > e + missing
    print(cases, "bounds checked,", positive, "needing an extra charge")
    for r in range(3, 15):
        cols = [1 << j for j in range(r)] + [3 << j for j in range(r-1)] + [1 << (r-1)]
        rows, answer, run = instance(r, cols, [*range(r, 2*r), *range(r)])
        assert run(rows, 1, r-1) == (r-1,) * (r-1) + (r,)
    print("one repeated nomination per merge on paths of ranks 3 to 14")


if __name__ == "__main__":
    main()
