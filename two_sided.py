"""Offline two-ended destructive meld trees. See TWO_SIDED.md.

A Node melds children, inserts xs, rejects lo minima and accepts hi maxima.
Here lo/hi count *pops*, not absolute quotas. Use quota() to impose quotas.
The solver expects an empty final live bag. Keys are distinct (break ties
by label). A comparison-model prototype, with no RAM-time guarantee.
"""
from dataclasses import dataclass, field
from functools import cmp_to_key
from itertools import chain


@dataclass
class Node:
    children: tuple = ()
    xs: tuple = ()
    lo: int = 0
    hi: int = 0
    n: int = field(init=False)
    rejects: int = field(init=False)
    accepts: int = field(init=False)
    live: int = field(init=False)

    def __post_init__(self):
        self.n = len(self.xs) + sum(c.n for c in self.children)
        self.rejects = self.lo + sum(c.rejects for c in self.children)
        self.accepts = self.hi + sum(c.accepts for c in self.children)
        self.live = self.n - self.rejects - self.accepts
        assert min(self.live, self.lo, self.hi) >= 0

    def labels(self):
        yield from self.xs
        for c in self.children:
            yield from c.labels()


def quota(children, xs, lower, upper):
    """Upper and lower bounds on accepted cardinality."""
    q = Node(tuple(children), tuple(xs))
    if max(q.accepts, lower) > min(q.n - q.rejects, upper):
        raise ValueError("infeasible quotas")
    return Node(q.children, q.xs, max(0, q.n - q.rejects - upper),
                max(0, lower - q.accepts))


def split(bag, lo, hi, key):
    ordered = sorted(bag, key=key)
    end = len(ordered) - hi
    return ordered[:lo], ordered[lo:end], ordered[end:]


def evaluate(t, key):
    """Reference and bounded local solves. Returns rejected, live, accepted."""
    left, mid, right = [], list(t.xs), []
    for c in t.children:
        l, m, r = evaluate(c, key)
        left.extend(l)
        mid.extend(m)
        right.extend(r)
    l, m, r = split(mid, t.lo, t.hi, key)
    return left + l, m, right + r


def pack_path(base, steps, key):
    """Each step contains an evaluated side subtree and two pop counts."""
    local = list(chain.from_iterable(m for (_, m, _), _, _ in steps))
    reject = list(chain.from_iterable(l for (l, _, _), _, _ in steps))
    accept = list(chain.from_iterable(r for (_, _, r), _, _ in steps))

    def extreme(high):
        # Count identical formal infinities without materialising them.
        d = base.live
        live, state = [], {}
        used = 0
        for (_, arrivals, _), lo, hi in steps:
            live.extend(arrivals)
            if high:
                take = min(hi, d)
                hi -= take
                other = max(0, lo - len(live))
                lo = min(lo, len(live))
            else:
                take = min(lo, d)
                lo -= take
                other = max(0, hi - len(live))
                hi = min(hi, len(live))
            used += other
            d -= take + other
            assert d >= 0
            l, live, r = split(live, lo, hi, key)
            state.update((x, 0) for x in l)
            state.update((x, 2) for x in r)
        state.update((x, 1) for x in live)
        return state, used

    high, f = extreme(True)
    low, g = extreme(False)
    parts = {(i, j): [] for i in range(3) for j in range(i, 3)}
    for x in local:
        parts[high[x], low[x]].append(x)
    reject += parts[0, 0]
    accept += parts[2, 2]
    x, y, z = parts[0, 1], parts[1, 2], parts[0, 2]
    sides = [base]
    if reject:
        sides.append(Node((), tuple(reject), len(reject), 0))
    if accept:
        sides.append(Node((), tuple(accept), 0, len(accept)))
    t = Node(tuple(sides), (), f, g)
    t = Node((t,), tuple(z), len(z), len(z))
    t = Node((t,), tuple(x+y), len(x), len(y))
    return Node((t,), tuple(parts[1, 1]))


def binary(t):
    items = [binary(c) for c in t.children if c.n] + [Node((), (x,)) for x in t.xs]
    if not items:
        return Node()
    while len(items) > 1:
        items = [Node(tuple(items[i:i+2])) if i+1 < len(items) else items[i]
                 for i in range(0, len(items), 2)]
    a = items[0]
    return Node(a.children, a.xs, a.lo + t.lo, a.hi + t.hi)


def batch(t, B, key):
    """Collapse each terminal and then each path with a single large input."""
    def walk(u):
        large = [c for c in u.children if c.n > B]
        if not large:
            l, m, r = evaluate(u, key)
            return Node((Node((), tuple(l), len(l)), Node((), tuple(r), 0, len(r))),
                        tuple(m)), [], 0
        if len(large) == 2:
            return Node(tuple(finish(c) for c in large), (), u.lo, u.hi), [], 0
        base, steps, size = walk(large[0])
        side = next(c for c in u.children if c is not large[0])
        steps.append((evaluate(side, key), u.lo, u.hi))
        size += side.n
        if size >= B:
            return pack_path(base, steps, key), [], 0
        return base, steps, size

    def finish(u):
        base, steps, _ = walk(u)
        return pack_path(base, steps, key) if steps else base

    return finish(binary(t))


def sample(t, key, witnesses):
    children = tuple(sample(c, key, witnesses) for c in t.children)
    xs = sorted(t.xs, key=key)
    reps = xs[::4]
    for i, x in enumerate(reps):
        witnesses[x] = xs[max(0, 4*i-3):4*i+1]
    lo = t.lo // 4
    hi = sum(c.live for c in children) + len(reps) - lo - (t.live+3)//4
    return Node(children, tuple(reps), lo, hi)


def prune(t, marked):
    children = tuple(prune(c, marked) for c in t.children)
    xs = tuple(x for x in t.xs if x not in marked)
    return quota(children, xs, t.accepts, t.n-t.rejects)


def reverse(t):
    return Node(tuple(reverse(c) for c in t.children), t.xs, t.hi, t.lo)


class Solver:
    def __init__(self, weights, B=1408):
        self.weights, self.B = weights, B
        self.comparisons = self.passes = self.fallbacks = 0

    def compare(self, x, y):
        self.comparisons += 1
        return -1 if (self.weights[x], x) < (self.weights[y], y) else 1

    def solve(self, t, sign=1):
        """Return the accepted labels. Small B allows stress tests of recursion."""
        assert t.live == 0
        if 2*t.rejects < t.n:
            return set(t.labels()) - self.solve(reverse(t), -sign)
        # Cache comparisons inside local calculations.
        cache = {}
        def local(x, y):
            if x == y:
                return 0
            if (x, y) not in cache:
                cache[x, y] = sign*self.compare(x, y)
                cache[y, x] = -cache[x, y]
            return cache[x, y]
        order = cmp_to_key(local)
        if t.n <= self.B:
            return set(evaluate(t, order)[2])
        self.passes += 1
        p = batch(t, self.B, order)
        witnesses = {}
        small = sample(p, order, witnesses)
        if small.n == t.n:
            assert self.B < 1408
            self.fallbacks += 1
            return set(evaluate(t, order)[2])
        winners = self.solve(small, sign)
        marked = {x for y in witnesses if y not in winners for x in witnesses[y]}
        if self.B >= 1408:
            assert 8*(small.n+t.n-len(marked)) <= 7*t.n
        if not marked:
            assert self.B < 1408
            self.fallbacks += 1
            return set(evaluate(t, order)[2])
        return self.solve(prune(t, marked), sign)
