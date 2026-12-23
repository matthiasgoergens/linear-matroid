"""Elementary deterministic offline delete-min, Python 3.10+.

The only key operation is <. Each occurrence has a unique position.
The result is a Boolean mask indexed by insertion number.
"""
from heapq import heappush, heappop


class _Key:
    """Tie-break once by original insertion index and reverse the whole order."""
    __slots__ = ("value", "index", "reverse")

    def __init__(self, value, index, reverse=False):
        self.value, self.index, self.reverse = value, index, reverse

    def __lt__(self, other):
        a, b = (other, self) if self.reverse else (self, other)
        # Determine lexicographic order with one strict key comparison.
        if a.index < b.index:
            return not b.value < a.value
        return a.value < b.value

    def flip(self):
        return _Key(self.value, self.index, not self.reverse)


def _local(keys, grows):
    """Exact simulation on one bounded-size block."""
    heap = []
    keep = [True] * len(keys)
    for i, (key, grow) in enumerate(zip(keys, grows)):
        heappush(heap, (key, i))
        if not grow:
            keep[heappop(heap)[1]] = False
    return keep


def _compress(keys, grows, block=256):
    """Return representative positions, compressed word, and disjoint groups.

    Group order is heaviest first, also for F. Offset |F| mod 4 is
    the fourth-smallest, eighth-smallest, ... rule in descending order.
    """
    reps, bits, groups = [], [], []
    for lo in range(0, len(keys), block):
        flags = _local(keys[lo:lo+block], grows[lo:lo+block])
        for grow in (False, True):
            group = [lo+i for i, kept in enumerate(flags) if kept == grow]
            group.sort(key=keys.__getitem__, reverse=True)
            offset = len(group) % 4 if grow else 0
            sample = group[offset::4]
            groups.append(group)
            reps.extend(sample)
            bits.extend([grow] * len(sample))
    return reps, bits, groups


def _lift(n, reps, chosen, groups):
    """In each group keep the heavy prefix through its lightest chosen rep."""
    cert = [False] * n
    for i, take in zip(reps, chosen):
        cert[i] = take
    for group in groups:
        keep = False
        for i in reversed(group):
            keep = keep or cert[i]
            cert[i] = keep
    return cert


def _contract(grows, cert):
    """Suffix minima of capacities minus certified prefix counts."""
    debt = 0
    reduced = []
    for grow, take in zip(reversed(grows), reversed(cert)):
        if take:
            debt += int(not grow)
        elif grow and debt:
            debt -= 1
            reduced.append(False)
        else:
            reduced.append(grow)
    assert debt == 0
    reduced.reverse()
    return reduced


def _solve(keys, grows):
    n = len(keys)
    if n <= 256:
        return _local(keys, grows)
    if 2 * sum(grows) < n:
        ans = _solve([x.flip() for x in reversed(keys)],
                     [not g for g in reversed(grows)])
        return [not b for b in reversed(ans)]

    reps, bits, groups = _compress(keys, grows)
    chosen = _solve([keys[i] for i in reps], bits)
    cert = _lift(n, reps, chosen, groups)
    rest = [i for i, fixed in enumerate(cert) if not fixed]
    assert 8 * (len(reps) + len(rest)) <= 7 * n
    ans = _solve([keys[i] for i in rest], _contract(grows, cert))
    for i, take in zip(rest, ans):
        cert[i] = take
    return cert


def survivors(values, grows):
    """Insert each value and immediately pop the minimum on a false bit."""
    if len(values) != len(grows):
        raise ValueError("one grow bit is required per insertion")
    return _solve([_Key(x, i) for i, x in enumerate(values)], list(map(bool, grows)))


def evaluate(operations):
    """None denotes delete-min (empty deletes ignored). Other values insert.

    Ties pop the earliest occurrence first. Return the mask in insertion order.
    """
    values, heights = [], []
    h = 0
    for op in operations:
        if op is None:
            if h:
                h -= 1
                heights[-1] = h
        else:
            values.append(op)
            h += 1
            heights.append(h)
    for i in range(len(heights) - 2, -1, -1):
        heights[i] = min(heights[i], heights[i+1])
    return survivors(values, [v > (heights[i-1] if i else 0)
                              for i, v in enumerate(heights)])
