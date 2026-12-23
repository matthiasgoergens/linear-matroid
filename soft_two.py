"""A static soft heap and an offline double-ended meld solver.

The solver needs only first reports from each insert-all, drain-all heap.
The executable uses median-of-medians as its block selector. Lean charges
the existing comparison-tree selection theorem for the same operation.
"""
from functools import cmp_to_key
from two_sided import Node, Solver, batch, evaluate, prune, reverse


def select(xs, k, key):
    """Return the label of zero-based rank k. Occurrences have distinct keys."""
    if len(xs) <= 5:
        return sorted(xs, key=key)[k]
    medians = [sorted(xs[i:i+5], key=key)[2] for i in range(0, len(xs)-4, 5)]
    pivot = select(medians, len(medians)//2, key)
    low, high = [], []
    for x in xs:
        if x != pivot:
            (low if key(x) < key(pivot) else high).append(x)
    if k == len(low):
        return pivot
    if k < len(low):
        return select(low, k, key)
    return select(high, k-len(low)-1, key)


class StaticSoftHeap:
    """Insert everything at construction. Raise the next block to its maximum.

    Its maximum leaves first on the resulting tie. The other block members
    are now corrupt and reported. They leave silently before any refill.
    """
    def __init__(self, xs, key):
        self.unraised = list(xs)
        self.key = key
        self.error = len(xs)//64
        self.raised = []
        self.effective = None

    def extract(self):
        if self.raised:
            return self.raised.pop(), ()
        if not self.unraised:
            raise IndexError("empty soft heap")
        y = select(self.unraised, min(self.error, len(self.unraised)-1), self.key)
        later, first = [], []
        for x in self.unraised:
            if x == y or self.key(x) < self.key(y):
                first.append(x)
                if x != y:
                    self.raised.append(x)
            else:
                later.append(x)
        self.unraised = later
        self.effective = y
        assert len(self.raised) <= self.error
        return y, tuple(first)


def soft_sample(t, key, batches, make_heap=StaticSoftHeap):
    children = tuple(soft_sample(c, key, batches, make_heap) for c in t.children)
    heap = make_heap(t.xs, key)
    reports = [x for _ in t.xs for x in heap.extract()[1]]
    reps = tuple(min(reports[i:i+4], key=key) for i in range(0, len(reports), 4))
    batches.append((t.xs, reps))
    k = t.lo//4
    j = len(reps) + sum(c.live for c in children) - k - (t.live+3)//4
    return Node(children, reps, k, j)


def scan(batches, accepted, key):
    losers = set()
    for xs, reps in batches:
        hits = [x for x in reps if x not in accepted]
        if hits:
            last = max(hits, key=key)
            losers.update(x for x in xs if key(x) <= key(last))
    return losers


def nodes(t):
    return 1 + sum(nodes(c) for c in t.children)


class SoftSolver(Solver):
    def __init__(self, weights, make_heap=StaticSoftHeap):
        super().__init__(weights, B=1944)
        self.make_heap = make_heap

    def solve(self, t, sign=1):
        assert t.live == 0
        if 2*t.rejects < t.n:
            return set(t.labels()) - self.solve(reverse(t), -sign)
        cache = {}

        def local(x, y):
            if x == y:
                return 0
            if (x, y) not in cache:
                cache[x, y] = sign*self.compare(x, y)
                cache[y, x] = -cache[x, y]
            return cache[x, y]

        key = cmp_to_key(local)
        if t.n <= self.B:
            return set(evaluate(t, key)[2])
        self.passes += 1
        p = t if 108*nodes(t) <= t.n else batch(t, self.B, key)
        batches = []
        small = soft_sample(p, key, batches, self.make_heap)
        assert small.n < t.n
        marked = scan(batches, self.solve(small, sign), key)
        assert 8*(small.n+t.n-len(marked)) <= 7*t.n
        return self.solve(prune(t, marked), sign)

    def classify(self, t):
        """Return minimum pops, survivors and maximum pops as label sets."""
        accepted = self.solve(Node((t,), (), t.live, 0))
        not_rejected = self.solve(Node((t,), (), 0, t.live))
        return set(t.labels()) - not_rejected, not_rejected - accepted, accepted
