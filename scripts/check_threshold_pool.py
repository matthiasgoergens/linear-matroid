"""Exercise the pooled filter, including duplicate thresholds and short lists."""
from random import Random
from check_double_sample import E, KEYS, ROWS, binary, greedy


def check(rng):
    rows = [binary(rng) for _ in ROWS]
    unions = [{0}]
    for row in rows:
        unions += [{a | b for a in u for b in row} for u in unions]
    wins = [[greedy(u, s) for s in range(E+1)] for u in unions]
    overflow = extras = ties = 0
    for a in range(len(unions)):
        for s in range(E+1):
            f = wins[a][s]
            common = sum(x for x in KEYS if x & wins[a][s | x])
            for x in KEYS:
                if x & common:
                    continue
                thresholds = []
                actual = set()
                for i in ROWS:
                    v = unions[a | i]
                    basis = wins[a | i][s]
                    assert not f & ~basis
                    if x & wins[a | i][s | x]:
                        actual.add(i)
                    if s & x:
                        y = E+1 if basis & x else 0
                    elif basis | x in v:
                        y = E+1
                    else:
                        y = max((z for z in KEYS if z & (basis ^ f) and
                                 ((basis ^ z) | x) in v), default=0)
                    if y:
                        thresholds.append((y, i))
                assert {i for y, i in thresholds if y > x} == actual
                ties += len(thresholds) != len(set(y for y, _ in thresholds))
                for cap in range(1, 5):
                    top = sorted(thresholds, reverse=True)[:cap]
                    if len(top) == cap and top[-1][0] > x:
                        assert len(actual) >= cap
                        overflow += 1
                    else:
                        kept = {i for _, i in top}
                        assert actual <= kept and len(kept) <= cap
                        extras += len(kept - actual)
    return overflow, extras, ties


if __name__ == "__main__":
    rng = Random(171695)
    totals = [sum(t) for t in zip(*(check(rng) for _ in range(500)))]
    assert min(totals) > 0
    print("128000 joint samples passed; overflow, false inclusions, ties:", totals)
