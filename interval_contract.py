"""Contract any set of slots in a feasible interval-job presentation.

Slots are numbered from zero. Both ends of a window are inclusive.
Returns original surviving slot IDs and windows in compressed coordinates.
"""


class Slack:
    """Minimum slack with range addition and first zero at or after r."""
    def __init__(self, n):
        self.size = 1 << (max(1, n)-1).bit_length()
        self.minimum = [0]*(2*self.size)
        self.lazy = [0]*(2*self.size)
        self.add(n, self.size, n+1)

    def apply(self, i, delta):
        self.minimum[i] += delta
        self.lazy[i] += delta

    def push(self, i):
        if self.lazy[i]:
            self.apply(2*i, self.lazy[i])
            self.apply(2*i+1, self.lazy[i])
            self.lazy[i] = 0

    def add(self, a, b, delta):
        def visit(i, lo, hi):
            if b <= lo or hi <= a:
                return
            if a <= lo and hi <= b:
                self.apply(i, delta)
                return
            self.push(i)
            mid = (lo+hi)//2
            visit(2*i, lo, mid)
            visit(2*i+1, mid, hi)
            self.minimum[i] = min(self.minimum[2*i], self.minimum[2*i+1])
        visit(1, 0, self.size)

    def first_zero(self, a):
        def visit(i, lo, hi):
            if hi <= a or self.minimum[i] > 0:
                return None
            if hi == lo+1:
                return lo
            self.push(i)
            mid = (lo+hi)//2
            ans = visit(2*i, lo, mid)
            return ans if ans is not None else visit(2*i+1, mid, hi)
        return visit(1, 0, self.size)


def contract(n, jobs, slots):
    removed = set(slots)
    kept = []
    index = [0]
    ends = [[] for _ in range(n)]
    for left, right in jobs:
        ends[left].append(right)
    for i in range(n):
        if i not in removed:
            kept.append(i)
        index.append(len(kept))
    slack = Slack(n)
    result = []
    for left in reversed(range(n)):
        if left in removed:
            slack.add(left, n, 1)
        for right in ends[left]:
            stop = slack.first_zero(right)
            if stop is None:
                slack.add(right, n, -1)
            else:
                slack.add(right, stop, -1)
                assert index[left] < index[stop+1]
                result.append((index[left], index[stop+1]-1))
    return kept, result


def contract_common_end(n, jobs, slots):
    """Linear work if every window meeting slots contains their maximum.

    Return None when the hypothesis fails. Windows have inclusive ends.
    """
    from slot_cross import assign

    removed = [False]*n
    last = -1
    for i in slots:
        removed[i] = True
        last = max(last, i)
    kept, index = [], [0]
    for i in range(n):
        if not removed[i]:
            kept.append(i)
        index.append(len(kept))
    starts = [[] for _ in range(n)]
    result = []
    for l, r in jobs:
        if index[r+1]-index[l] == r+1-l:
            result.append((index[l], index[r+1]-1))
        elif r < last:
            return None
        else:
            starts[l].append(r)

    # Record future extraction numbers, determined without the priorities.
    ends = [[] for _ in range(n)]
    first, extract = [], []
    free = 0
    for l in reversed(range(n)):
        free += removed[l]
        for r in starts[l]:
            ends[r].append(len(first))
            first.append(len(extract))
            if free:
                free -= 1
            else:
                extract.append(l)

    # Allocate the first unused extraction after each insertion, in
    # descending deadline order. Dummy tail slots absorb unextracted keys.
    m = len(first)
    order = [j for bucket in reversed(ends) for j in bucket]
    times = assign(m, [(a, m) for a in first], order, [True]*m)
    for r, bucket in enumerate(ends):
        for j in bucket:
            if times[j] < len(extract):
                result.append((index[extract[times[j]]], index[r+1]-1))
    return kept, result
