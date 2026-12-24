"""Check first hits for the reference pivot solver. See PIVOTS.md."""
import random
from itertools import product

import pivot_scan as quick


def family(height):
    parents, caps, starts = [], [], []

    def visit(h):
        start = len(parents)
        children = [visit(h-1), visit(h-1)] if h > 1 else []
        v = len(parents)
        for child in children:
            parents[child] = v
        parents.append(-1)
        caps.append(v + 1 - start)
        starts.append(2 * start)
        return v

    visit(height)
    return parents, caps, starts


class Trace:
    """Inspect the component just before quick.py performs its pivot scan."""
    def __init__(self, parents, starts, choose):
        self.parents, self.starts, self.choose = parents, starts, choose
        self.hit = set()
        self.scans = 0

    def choice(self, items):
        x = self.choose(items)
        self.scans += len(items) - 1
        active = set(items)
        v = x // 2
        charge = 0
        while v >= 0 and v not in self.hit:
            support = range(self.starts[v], 2*v + 2)
            assert active.issuperset(support)
            charge += len(support)
            self.hit.add(v)
            v = self.parents[v]
        assert charge <= 2 * (len(items) - 1)
        return x


def check(h, choose):
    parents, caps, starts = family(h)
    n = 2 * len(parents)
    trace = Trace(parents, starts, choose)
    counter = quick.Counter(list(reversed(range(n))))
    answer = quick.solve(parents, caps, [i//2 for i in range(n)], counter, rng=trace)
    assert answer == set(range(0, n, 2))
    assert len(trace.hit) == len(parents)
    assert trace.scans == counter.comparisons
    assert h * (n + 2) - n <= 2 * trace.scans
    return trace.scans / n


if __name__ == "__main__":
    rng = random.Random(947)
    for h in range(1, 11):
        means = sum(check(h, rng.choice) for _ in range(30)) / 30
        median = check(h, lambda xs: sorted(xs)[len(xs)//2])
        print(f"h={h:2d}  comparisons/item: random mean {means:.3f}, median {median:.3f}")
    for h, rule in product(range(1, 8), (min, max)):
        check(h, rule)
