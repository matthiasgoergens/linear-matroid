"""Small Horn closure systems. Ranks are used only as hidden comparison keys.

Test all pilot masks on both axes, all proper recursive subsamples for the
capped scans, and complete random alternating runs. No comparison timing.
"""
from collections import Counter
from functools import lru_cache
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def system(rng, n, stats):
    keys = tuple(range(n))
    rank = rng.sample(keys, n)

    def cell(i, j):
        return 1 << (n*i + j)

    cells = [cell(i, j) for i in keys for j in keys]
    rules = [(sum(rng.sample(cells, rng.choice([1, 2, 2, 3]))), rng.choice(cells))
             for _ in range(rng.randrange(n, 3*n*n))]
    if rng.random() < .25:
        rules.append((0, rng.choice(cells)))

    @lru_cache(None)
    def close(mask):
        while True:
            before = mask
            for premise, conclusion in rules:
                if mask & premise == premise:
                    mask |= conclusion
            if mask == before:
                return mask

    @lru_cache(None)
    def longest(base, available):
        # All possible orders of legal additions, allowing early stopping.
        return max((1 + longest(close(base | e), available)
                    for e in bits(available & ~base)), default=0)

    def height(base, available):
        return longest(close(base), available)

    def active(rows, cols):
        return sum(cell(i, j) for i in rows for j in cols if rank[i] < rank[j])

    def check_bill(axis):
        strips = [active(keys, [i]) if axis else active([i], keys) for i in keys]
        total = height(0, sum(strips))
        masks = range(1 << n)
        unions = [sum(row for i, row in enumerate(strips) if mask >> i & 1)
                  for mask in masks]
        added = removed = 0
        for mask, union in enumerate(unions):
            bill = sum(height(union ^ row, row) for i, row in enumerate(strips)
                       if mask >> i & 1)
            assert bill <= height(0, union) <= total
            removed += bill
            added += sum(height(union, row) for i, row in enumerate(strips)
                         if not mask >> i & 1)
            stats['pilot masks'] += 1
        assert added == removed <= len(masks) * total

    def scan(axis, target, pool, base, cap, exhaustive, depth=0):
        # The requested true cells are precisely a prefix of this order.
        order = sorted(pool, key=rank.__getitem__, reverse=not axis)
        seq = tuple(cell(j, target) if axis else cell(target, j) for j in order)
        position = {e: pos for pos, e in enumerate(seq)}
        true = active(pool, [target]) if axis else active([target], pool)
        assert sum(seq[:true.bit_count()]) == true

        def greedy(items):
            chosen = []
            state = close(base)
            for e in items:
                if not state & e:
                    chosen.append(e)
                    state = close(state | e)
            return tuple(chosen)

        def combine(items, pilot, report):
            jumps, sentinel = report
            keep = list(jumps)
            for e in items:
                if e in pilot or close(base) & e:
                    continue
                state = close(base)
                boundary = sentinel
                for z in jumps:
                    state = close(state | z)
                    if state & e:
                        boundary = z
                        break
                if boundary is None or position[e] < position[boundary]:
                    keep.append(e)
            merged = greedy(sorted(keep, key=position.__getitem__))
            if len(merged) >= cap:
                return merged[:cap-1], merged[cap-1]
            if sentinel is not None:
                stats['inherited stops'] += 1
            return merged, sentinel

        @lru_cache(None)
        def reports(items):
            if not items:
                return {((), None)}
            # A full sample can be redrawn without changing the subproblem.
            full = (1 << len(items)) - 1
            masks = range(full) if exhaustive else [rng.randrange(full)]
            outputs = set()
            for mask in masks:
                pilot = tuple(e for i, e in enumerate(items) if mask >> i & 1)
                for report in reports(pilot):
                    out = combine(items, pilot, report)
                    jumps, stop = out
                    cut = len(items) if stop is None else items.index(stop)
                    assert len(jumps) < cap and jumps == greedy(items[:cut])
                    if stop is not None:
                        # A legal subsequence ending exactly at stop need
                        # not be a prefix of the full greedy jump list.
                        states = {(close(base), 0)}
                        for e in items[:cut]:
                            states |= {(close(s | e), k+1) for s, k in states
                                       if not s & e and k+1 < cap}
                        assert any(k == cap-1 and not s & stop for s, k in states)
                        if true & stop:
                            assert height(base, true) >= cap
                            stats['active stops'] += 1
                    stats['merges'] += 1
                    outputs.add(out)
            return outputs

        direct = greedy([e for e in seq if e & true])
        for jumps, stop in reports(seq):
            if stop is None or not stop & true:
                result = tuple(e for e in jumps if e & true)
                assert result == direct
            else:
                assert height(base, true) >= cap
                stats['descents'] += 1
                pilot = [i for i in pool if rng.randrange(2)]
                answer = scan(axis, target, pilot, base, 2*cap, False, depth+1)
                covered = close(base | answer)
                result = tuple(bits(answer | (true & ~covered)))
                stats['max depth'] = max(stats['max depth'], depth+1)
            assert not sum(result) & ~true
            assert close(base | sum(result)) == close(base | true)
        reports.cache_clear()
        return sum(result)

    def alternate(rows, cols, axis):
        if not rows or not cols:
            return 0
        side = cols if axis else rows
        pilot = tuple(i for i in side if rng.randrange(2))
        small = (rows, pilot) if axis else (pilot, cols)
        frozen = alternate(*small, 1-axis)
        answer = frozen
        for i in side:
            if i not in pilot:
                answer |= scan(axis, i, rows if axis else cols, frozen,
                               rng.randrange(1, n+1), False)
        want = active(rows, cols)
        assert not answer & ~want and close(answer) == close(want)
        return answer

    for axis in (0, 1):
        check_bill(axis)
        for target in keys:
            other = [i for i in keys if i != target and rng.randrange(2)]
            base = active(keys, other) if axis else active(other, keys)
            for cap in range(1, n+1):
                scan(axis, target, keys, base, cap, True)
        alternate(keys, keys, axis)
        stats['alternating runs'] += 1


if __name__ == '__main__':
    rng = Random(3867)
    counts = Counter()
    for size in (3, 4, 5):
        for _ in range(40):
            system(rng, size, counts)
    print(dict(counts))
