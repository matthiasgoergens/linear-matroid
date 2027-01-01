"""Check truncated auxiliary repair and both vote bounds on small tables."""
from itertools import product
from check_fractional_probes import check
from check_stable_probes import larger


def coloured(m, low, high, d):
    X = (1 << d) - 1
    anchors = [1 << (d+i) for i in range(m)]
    # Colour copies sorted by anchor then red before blue.
    copies = [(i, colour) for i in range(m) for colour in (0, 1)]
    bases = {}
    for j in range(1 << d):
        r = X ^ j
        for f in range(1 << m):
            if f.bit_count() != j.bit_count() or high[r | f << d] != d:
                continue
            for h in range(1 << m):
                if h.bit_count() != m-j.bit_count() or low[j | h << d] != m:
                    continue
                base = frozenset((i, c) for i, c in copies if (f, h)[c] >> i & 1)
                bases.setdefault(base, []).append((j, f << d, h << d))
    return bases


def test(m, low, high, stats, d=3):
    X = (1 << d) - 1
    anchors = [1 << (d+i) for i in range(m)]
    outsiders = [1 << i for i in range(d)]
    Y = sum(anchors)
    copies = [(i, colour) for i in range(m) for colour in (0, 1)]
    bases = coloured(m, low, high, d)
    prefix = 0
    gaps = []
    for i, y in enumerate(anchors):
        gap = min(low[s | prefix] + high[s | prefix] - s.bit_count() - i
                  for s in range(X+1))
        assert gap == max(sum(a < i for a, _ in b) for b in bases) - i
        gaps.append(gap)
        prefix |= y
    stats['tables'] += 1
    base = frozenset((i, 0) for i in range(m))
    t = 0
    while True:
        bad = {i for i, c in base if not c and any(
            base - {(i, c)} | {(a, 1)} in bases and (a, 1) not in base
            for a in range(i))}
        assert all(gaps[i] > t for i in bad)
        assert all(gaps[i] > t for i, c in base if c and (i, 0) not in base)
        excluded = sum(anchors[i] for i in bad)
        assert 2*(sum(c == 0 for _, c in base)-len(bad)) >= m-2*sum(g > t for g in gaps)
        for j, f, h in bases[base]:
            r = X ^ j
            probes = []
            for x in outsiders:
                if not x & j:
                    continue
                target = max((y for y in anchors if y & (f ^ excluded)
                              and high[r | (f ^ y) | x] == d), default=0)
                if target:
                    assert not any(y < target and not y & h and
                                   low[(j ^ x) | h | y] == m for y in anchors)
                probes.append((x, target))
            stats['splits'] += 1
            # Every slot assignment, ordering outsiders by label within a slot.
            for slots in product(range(m+1), repeat=len(probes)):
                early = won = lost = p = 0
                for i in range(m+1):
                    for (x, target), slot in zip(probes, slots):
                        if slot == i:
                            early += target > p & Y
                            won += low[p | x] > low[p]
                            lost += high[r | p | x] == high[r | p]
                            p |= x
                    if i < m:
                        p |= anchors[i]
                assert early <= won and len(probes)-early <= lost+len(bad)
                stats['orders'] += 1
        reps = {}
        for row in sorted(base):
            nominee = next(x for x in copies if base - {row} | {x} in bases)
            reps[nominee] = row
        updated = base.difference(reps.values()).union(reps)
        if updated == base:
            break
        assert updated in bases
        base = updated
        t += 1
        stats['updates'] += 1


if __name__ == '__main__':
    check(test)
    larger(test)
