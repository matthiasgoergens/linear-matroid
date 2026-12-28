"""Fresh uniform pivot scans on four staircase families. See PIVOTS.md."""
import random
from statistics import mean

import pivot_scan as quick
from check_pivot_tree import family


class Inspect:
    def __init__(self, rng, par, caps, starts, reverse, chain):
        self.rng = rng
        self.par, self.starts, self.chain = par, starts, chain
        self.cost = 0
        self.hit = set()
        self.required = set()
        depth = [0] * len(par)
        for v in reversed(range(len(par))):
            if par[v] != -1:
                depth[v] = 1 + depth[par[v]]
            if not reverse or caps[v] > depth[v]:
                self.required.add(v)

    def choice(self, items):
        x = self.rng.choice(items)
        self.cost += len(items) - 1
        active = set(items)
        v = x // 2
        charged = 0
        while v >= 0 and v not in self.hit:
            self.hit.add(v)
            if v in self.required:
                support = range(self.starts[v], 2*v+2)
                if not charged:  # largest newly hit support contains the rest
                    assert active.issuperset(support)
                charged += len(support)
            v = self.par[v]
        if not self.chain:
            assert charged <= 2 * (len(items) - 1)
        return x


def cell(h, chain, reverse, rng, reps):
    par, caps, starts = family(h)
    m = len(par)
    if chain:
        par = list(range(1, m)) + [-1]
        caps, starts = list(range(1, m+1)), [0]*m
    owner = [x//2 for x in range(2*m)]
    weights = list(range(2*m))
    if not reverse:
        weights.reverse()
    exact = quick.reference(par, caps, owner, weights)
    if not reverse:
        assert exact == set(range(0, 2*m, 2))
    elif chain:
        assert exact == set(range(m, 2*m))
    costs = []
    for _ in range(reps):
        trace = Inspect(rng, par, caps, starts, reverse, chain)
        counter = quick.Counter(weights)
        result = quick.solve(par, caps, owner, counter, rng=trace)
        assert result == exact and counter.comparisons == trace.cost
        assert trace.required <= trace.hit
        if not chain:
            assert sum(2*caps[v] for v in trace.required) <= 2*trace.cost
        costs.append(trace.cost / (2*m))
    return mean(costs)


if __name__ == "__main__":
    print("n  chain-forward chain-reverse binary-forward binary-reverse")
    for h in (3, 5, 7, 9, 11):
        data = [cell(h, chain, reverse, random.Random(1234+h), 30)
                for chain in (True, False) for reverse in (False, True)]
        print(2*((1<<h)-1), *(f"{x:.3f}" for x in data))
