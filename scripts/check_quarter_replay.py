"""Check two passes of quarter-unit transfers on all six-label binary half starts.

Each state is indexed by the target basis and the set of labels still at
one half in the virtual vector. Count complete schedules by dynamic programming.
"""
from collections import Counter
from functools import lru_cache

from check_reservation_paths import families


E = 63
SETS = range(E+1)
BITS = [1 << i for i in range(6)]
UP = {(x, y): [s for s in SETS if s & x and not s & y]
      for x in BITS for y in BITS if x != y}


def schedules(bases, start, target, chosen, stats):
    # start, target and virtual are rank slacks in half units. Adding
    # two such arrays gives the slack of their midpoint in quarter units.
    initial_tight = [s for s in SETS if not start[s]]
    exchanges = [(x, y) for x, y in UP if x & chosen and not y & chosen
                 and chosen ^ x ^ y in bases]

    @lru_cache(None)
    def visit(live):
        stats['states'] += 1
        virtual = [target[s] + 2*(s & chosen & live).bit_count() - (s & live).bit_count()
                   for s in SETS]
        assert min(virtual) == 0 and virtual[E] == 0
        assert all(virtual[s] == 0 for s in initial_tight)
        if not live:
            assert virtual == target
            return 1

        first = [a+b for a, b in zip(start, virtual)]
        replay = [a+b for a, b in zip(target, virtual)]
        covered = total = 0
        for x, y in exchanges:
            if not x & live or not y & live:
                continue
            up, down = UP[x, y], UP[y, x]
            if any(virtual[s] == 0 for s in up):
                continue
            # Positive slack on *both* sides guarantees a reversible
            # quarter step and no loss of any tight cut on the forward move.
            assert min(first[s] for s in up) >= 1
            assert min(first[s] for s in down) >= 1
            assert min(replay[s] for s in up) == 1
            assert min(replay[s] for s in down) >= 1
            covered |= x | y
            stats['moves'] += 1
            total += visit(live ^ x ^ y)
        assert covered == live, (bases, chosen, live, covered)
        return total

    return visit(E)


def check():
    stats = Counter()
    for bases in families():
        rank = [max((s & b).bit_count() for b in bases) for s in SETS]
        start = [2*r - s.bit_count() for s, r in enumerate(rank)]
        if min(start) < 0:
            continue
        stats['matroids'] += 1
        for b in bases:
            target = [2*(r - (s & b).bit_count()) for s, r in enumerate(rank)]
            if any(t and not a for a, t in zip(start, target)):
                continue
            stats['targets'] += 1
            stats['schedules'] += schedules(bases, start, target, b, stats)
    assert stats == Counter(matroids=405, targets=3480, states=31440,
                            moves=50400, schedules=25920)
    print(stats)


if __name__ == '__main__':
    check()
