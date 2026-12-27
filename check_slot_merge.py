"""Exhaust the compression and the cover gadget for one outsider."""
from itertools import product


def trees(lo, hi):
    if hi == lo + 1:
        yield 1 << lo
    for mid in range(lo + 1, hi):
        for left in trees(lo, mid):
            for right in trees(mid, hi):
                yield left, right


def rows(t):
    return t if isinstance(t, int) else rows(t[0]) | rows(t[1])


def nodes(t):
    yield rows(t)
    if not isinstance(t, int):
        for child in t:
            yield from nodes(child)


def initial(t, holes):
    if not rows(t) & holes:
        yield rows(t)
    elif not isinstance(t, int):
        for child in t:
            yield from initial(child, holes)


def subsets(mask):
    original = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & original


def check(t):
    cases = 0
    blocks = list(nodes(t))
    # Per row: retained hole, erased hole, eligible nonhit, required hit.
    for state in product(range(4), repeat=rows(t).bit_count()):
        keep, erased, _, hits = [
            sum(1 << i for i, s in enumerate(state) if s == v) for v in range(4)
        ]
        leaves = list(initial(t, keep | erased))
        # Compare against arbitrary purchases on the full tree.
        possible = {0: 0}
        for b in blocks:
            if not b & keep:
                for paid, price in list(possible.items()):
                    possible[b | paid] = min(possible.get(b | paid, 100), price + 1)
        optimum = min(p for b, p in possible.items() if hits & ~b == 0)
        base = sum(1 << i for i, b in enumerate(leaves) if b & hits)
        for extra in subsets(((1 << len(leaves)) - 1) ^ base):
            live = base | extra
            # For each distinct cluster take the smallest containing node.
            clusters = {}
            for b in blocks:
                mask = live & sum(1 << i for i, z in enumerate(leaves) if z & b == z)
                if mask.bit_count() >= 2:
                    clusters[mask] = b
            assert len(clusters) == max(0, live.bit_count() - 1)
            # Enumerate right leaf purchases. An internal vertex must
            # be selected iff some incident edge remains uncovered.
            cost = min(
                (base | more).bit_count() + sum(
                    bool(b & keep or mask & ~(base | more))
                    for mask, b in clusters.items()
                )
                for more in subsets(extra)
            )
            assert cost == len(clusters) + optimum, (t, state, extra)
            cases += 1
    return cases


if __name__ == "__main__":
    print(sum(check(t) for n in range(1, 6) for t in trees(0, n)), "cases passed")
