"""Minimum-price occupied slots for compulsory unit jobs [lo,hi)."""
from bisect import bisect_right
from heapq import heapify, heappop


class Sweep:
    def __init__(self, cost, jobs):
        n = len(cost)
        self.jobs = [[] for _ in range(n+1)]
        cuts = [False]*(n+1)
        cuts[0] = cuts[n] = True
        for lo, hi in jobs:
            if not 0 <= lo < hi <= n:
                raise ValueError("invalid window")
            cuts[lo] = cuts[hi] = True
            self.jobs[hi].append(lo)
        self.index = {}
        self.groups = []
        for x in range(n+1):
            if cuts[x]:
                self.index[x] = len(self.groups)
                if x < n:
                    self.groups.append([])
            if x < n:
                self.groups[-1].append((cost[x], x))
        self.ends = list(self.index)
        self.size = 1
        while self.size < len(self.groups):
            self.size *= 2
        self.low = [0]*(2*self.size)
        self.add = [0]*(2*self.size)
        self.best = [None]*(2*self.size)
        for i, group in enumerate(self.groups):
            heapify(group)
            self.best[self.size+i] = group[0]
        for v in reversed(range(1, self.size)):
            self.pull(v)

    def pull(self, v):
        a, b = 2*v, 2*v+1
        self.best[v] = min((x for x in (self.best[a], self.best[b])
                            if x is not None), default=None)
        self.low[v] = self.add[v] + min(self.low[a], self.low[b])

    def update(self, left, right, delta, v=1, start=0, end=None):
        if end is None:
            end = self.size
        if right <= start or end <= left:
            return
        if left <= start and end <= right:
            self.add[v] += delta
            self.low[v] += delta
            return
        mid = (start+end)//2
        self.update(left, right, delta, v*2, start, mid)
        self.update(left, right, delta, v*2+1, mid, end)
        self.pull(v)

    def last_zero(self, limit, v=1, start=0, end=None, carry=0):
        if end is None:
            end = self.size
        if start > limit or carry+self.low[v] > 0:
            return None
        if end-start == 1:
            return start
        mid = (start+end)//2
        carry += self.add[v]
        x = self.last_zero(limit, v*2+1, mid, end, carry)
        if x is None:
            x = self.last_zero(limit, v*2, start, mid, carry)
        return x

    def cheapest(self, left, right):
        a, b = left+self.size, right+self.size
        options = []
        while a < b:
            if a % 2:
                options.append(self.best[a])
                a += 1
            if b % 2:
                b -= 1
                options.append(self.best[b])
            a //= 2
            b //= 2
        return min((x for x in options if x is not None), default=None)

    def run(self):
        result = set()
        for deadline, starts in enumerate(self.jobs):
            for release in starts:
                l, r = self.index[release], self.index[deadline]
                z = self.last_zero(l)
                item = self.cheapest(z, r)
                if item is None:
                    raise ValueError("infeasible")
                _, x = item
                result.add(x)
                i = bisect_right(self.ends, x)-1
                group = self.groups[i]
                heappop(group)
                v = self.size+i
                self.best[v] = group[0] if group else None
                while v > 1:
                    v //= 2
                    self.pull(v)
                self.update(min(l,i)+1, max(l,i)+1, 1 if i > l else -1)
        return result


def occupied(cost, jobs):
    return Sweep(cost, jobs).run()


def cached_occupied(cost, jobs):
    """O(n + sum of window lengths) time, including structural work."""
    n = len(cost)
    buckets = [[] for _ in range(n+1)]
    for l, r in jobs:
        if not 0 <= l < r <= n:
            raise ValueError("invalid window")
        buckets[r].append(l)
    slack = [0]*(n+1)
    best = [None]*(n+1)
    used = [False]*n

    def include(a, i):
        if used[i]:
            return a
        item = cost[i], i
        return item if a is None else min(a, item)

    for r, starts in enumerate(buckets):
        for l in starts:
            a = best[l]
            for i in range(l, r):
                a = include(a, i)
            if a is None:
                raise ValueError("infeasible")
            _, x = a
            used[x] = True
            for t in range(min(l, x)+1, r):
                slack[t] += (t <= x) - (t <= l)
                best[t] = include(best[t-1], t-1) if slack[t] else None
    return {i for i in range(n) if used[i]}
