"""Finite checks for SHUFFLE_COUNTS and LEVEL_REPLAY, not complexity tests."""
from itertools import combinations, permutations
from random import Random

rng = Random(1001)


def central_blocks(order):
    n = len(order)
    positions = {x: i for i, x in enumerate(order)}
    level = [[i] for i in range(n)]
    blocks = {}
    h = 0
    while level:
        for i, a in enumerate(level):
            m = a[(len(a)-1)//2]
            b = sorted(range(i << h, (i+1) << h), key=positions.get)
            assert min(b.index(m)+1, len(b)-b.index(m))*4 >= len(b)
            blocks[i, h] = m
        h += 1
        step = 2 if h >= 8 and h % 2 == 0 else 1
        level = [sorted(x+y, key=positions.get)[step-1::step]
                 for x, y in zip(level[::2], level[1::2])]
    return blocks


def robust(n, d):
    shuffled = []

    def visit(lo, hi):
        if hi-lo == 1:
            shuffled.append(lo)
            return
        mid = (hi+lo)//2
        parts = [(lo, mid), (mid, hi)]
        rng.shuffle(parts)
        for part in parts:
            visit(*part)

    visit(0, n)
    dropped = set(rng.sample(shuffled, d))
    order = [x for x in shuffled if x not in dropped]
    for x in dropped:
        order.insert(rng.randrange(len(order)+1), x)
    pos = {x: i for i, x in enumerate(order)}
    blocks = central_blocks(order)
    ignored = set(dropped)

    def proxy(i, h):
        if h == 0:
            return [i]
        children = [(j, h-1) for j in [2*i, 2*i+1]]
        children.sort(key=lambda c: pos[blocks[c]])
        out = []
        for child in children:
            part = proxy(*child)
            if len(dropped.intersection(part))*16 >= len(part):
                ignored.update(part)
            out.extend(part)
        return out

    q = proxy(0, n.bit_length()-1)
    assert len(ignored) <= 17*d
    assert [x for x in q if x not in ignored] == [x for x in order if x not in ignored]


def independent(columns):
    span = {0}
    for x in columns:
        if x in span:
            return False
        span |= {x ^ y for y in span}
    return True


def counts():
    # Exhaust all orders of five child packets for random binary matroids.
    # Compare count-based projections with actual interval-minor bases.
    parts = [{0, 1}, {2}, {3, 4, 5}, {6}, {7, 8}]
    for _ in range(15):
        cols = [rng.randrange(32) for _ in range(9)]
        sets = [frozenset(s) for k in range(6) for s in combinations(range(9), k)
                if independent(cols[i] for i in s)]
        bases = [s for s in sets if len(s) == len(sets[-1])]
        for perm in permutations(parts):
            prefix = set()
            families = []
            for group in perm:
                before = max(len(s & prefix) for s in bases)
                prefix.update(group)
                after = max(len(s & prefix) for s in bases)
                families.append({s & group for s in bases
                                 if len(s & prefix) == after and len(s & group) == after-before})
            sizes = [len(next(iter(f))) for f in families]
            eligible = [s for s in bases if [len(s & g) for g in perm] == sizes]
            assert all(f == {s & g for s in eligible} for f, g in zip(families, perm))


def decode():
    for p in permutations(range(8)):
        # Four children of size two, true child order 0,1,2,3.
        keep = []
        for x in p:
            keep.append(1+max((k for y, k in zip(p, keep) if y//2 <= x//2), default=0))
        left = max(keep)
        live = set()
        for x, k in reversed(list(zip(p, keep))):
            if k == left and (not live or x//2 <= min(live)//2):
                live.add(x)
                left -= 1
        assert len(live) == max(keep)
        coord = max(range(2), key=lambda a: sum(x % 2 == a for x in live))
        rest = [x//2 for x in p if x in live and x % 2 == coord]
        assert rest == sorted(rest) and 2*(4-len(rest)) <= 8-len(live)


if __name__ == '__main__':
    counts()
    decode()
    for h in range(1, 14):
        for d in {0, 1, 2**h//64, 2**h//8}:
            robust(2**h, d)
    print('Passed 1,800 child orders, 40,320 decodings and dyadic tests through 8,192 leaves.')
