"""Check both threshold decoders and the balanced-buffer bound."""
from functools import lru_cache
from itertools import permutations
from random import Random


def check(n, columns, orders):
    labels = frozenset(range(n))
    L = n.bit_length()

    @lru_cache(2048)
    def rank(s):
        rows = {}
        for i in s:
            v = columns[i]
            while v:
                k = v.bit_length()
                if k not in rows:
                    rows[k] = v
                    break
                v ^= rows[k]
        return len(rows)

    def visits(pre, buf):
        end = pre.union(buf)
        forced = {x for x in buf if rank(end-{x}) < rank(end)}
        active = [x for x in buf if x not in forced and rank(pre|{x}) > rank(pre)]
        if not active:
            return 0
        pre = pre.union(forced)
        j = len(active)//2
        return (len(active) + visits(pre, active[:j])
                + visits(pre.union(active[:j+1]), active[j+1:]))

    for order in orders:
        basis = frozenset()
        for x in order:
            if rank(basis | {x}) > len(basis):
                basis |= {x}
        exchange = {x: set() for x in labels}
        for b in basis:
            for x in labels-basis:
                if rank(basis-{b}|{x}) == len(basis):
                    exchange[b].add(x)
                    exchange[x].add(b)
        saving = 0
        for keep, seq in [(basis, order), (labels-basis, order[::-1])]:
            pos = {x: i+1 for i, x in enumerate(seq)}
            for x in labels-keep:
                y = max(exchange[x], key=pos.get, default=None)
                delta = pos[x] - (pos[y] if y is not None else 0)
                assert delta > 0
                if y is None:
                    continue
                # Recover y independently by scanning the original order
                # with x absent, regardless of the encoding direction.
                pre = frozenset()
                for z in order:
                    if x == z:
                        continue
                    pre |= {z}
                    if rank(pre | {x}) == rank(pre):
                        break
                assert z == y
                saving += (L-delta.bit_length())//2
        assert visits(frozenset(), order) <= 8*n + 4*saving


if __name__ == '__main__':
    rng = Random(526)
    for i in range(12):
        check(6, [rng.randrange(8) for _ in range(6)], permutations(range(6)))
    for n in (16, 32, 64):
        # Parallel pairs. Random order and after adaptive adjacency edits.
        cols = [1 << (i//2) for i in range(n)]
        def orders():
            for _ in range(10):
                a = rng.sample(range(n), n)
                yield a
                for x in range(0, n//n.bit_length(), 2):
                    a.remove(x+1)
                    a.insert(a.index(x)+1, x+1)
                yield a
            yield list(range(n))
        check(n, cols, orders())
    print('8640 exhaustive orders plus 63 paired examples')
