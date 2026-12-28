"""Exact local enumeration and integrated checks of the frozen minor."""
from collections import Counter
from itertools import product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_repair import repair
from freeze_pivots import decide, predict


class Coin:
    def __init__(self, face):
        self.face = face

    def randrange(self, n):
        assert n == 2
        return self.face


def local():
    cases = 0
    for n in range(2, 7):
        ground = set(range(n))
        for cut in range(1, n):
            left = set(range(cut))
            for bits in product(range(2), repeat=n):
                y = {x for x in ground if bits[x]}
                for u in (2, 5):
                    totals = [0]*(n+1)
                    for flags in product(range(2), repeat=n):
                        probes = {x for x in ground if flags[x]}
                        weight = (u-1)**(n-len(probes))
                        for face in (0, 1):
                            yes, no, hold = set(), set(), set()
                            decide(left, ground-left, probes, y, Coin(face), yes, no, hold)
                            for r in range(n+1):
                                dirty = y ^ set(range(r))
                                fresh = ((yes-y) | (no & y)) - dirty
                                totals[r] += weight*(2*len(fresh)-len(hold & dirty))
                    assert max(totals) <= 0, (n, cut, bits, u, totals)
                    cases += n+1
    return cases


def check(order, pred, color, rank, rng, stats):
    pos = {x: i for i, x in enumerate(order)}
    ground, fixed = set(order), set()
    g = scan(rank, frozenset(), order)
    def trace(j, active, frozen, before, winners, yes, no, hold):
        live = active | set(frozen)
        assert frozen == sorted(set(frozen), key=pos.get)
        y = scan(rank, frozenset(fixed), sorted(live, key=pos.get))
        for x, earlier in before.items():
            assert earlier == {z for z in live if pos[z] < pos[x]}
        assert winners == y & before.keys()
        retired = yes | no
        if j:
            assert retired <= active
        else:
            assert retired == live
        fixed.update(yes)
        tail = scan(rank, frozenset(fixed), sorted(live-retired, key=pos.get))
        assert len(tail ^ (y-retired)) <= len(yes ^ (y & retired))
        stats['held'] += len(hold)
        stats['extrapolated'] += len(retired - before.keys())
        stats['mistakes'] += len(yes ^ (y & retired))
    def cheaper(x, y):
        stats['comparisons'] += 1
        return pos[x] < pos[y]
    guess = predict(pred, color, rank, cheaper, rng, trace)
    assert fixed == guess
    assert repair(rank, order, guess, 4, rng) == g
    stats['cases'] += 1


if __name__ == '__main__':
    print('exact local checks', local())
    stats, rng = Counter(), Random(723)
    for i in range(500):
        order, pred = [], {}
        sizes = [8] if i % 10 == 0 else rng.sample([1, 2, 4, 8, 16, 32, 64], 5)
        for size in sizes:
            batch = list(range(len(order), len(order)+size))
            rng.shuffle(batch)
            pred.update({x: set(order) for x in batch})
            order.extend(batch)
        n = len(order)
        cols = [rng.getrandbits(rng.randrange(n+1)) for _ in order]
        loops = set(rng.sample(order, n//4))
        if n == 8:
            rank = vamos
        elif i % 2:
            rank = lambda s: len(greedy(cols, (), s))
        else:
            rank = lambda s: min(n//2, len(s-loops))
        check(order, pred, dict.fromkeys(order, 0), rank, rng, stats)
    assert all(stats[k] for k in ('held', 'mistakes', 'extrapolated'))
    print(dict(stats))
