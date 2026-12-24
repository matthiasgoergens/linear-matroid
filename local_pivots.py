"""Sorted local pivots for closed two-ended trees. See PIVOTS.md."""
from functools import cmp_to_key
from two_sided import Node, Solver, evaluate, prune, reverse


def split_at(xs, k, key):
    """Unordered bottom k and remainder, by median of medians."""
    if k == 0 or k == len(xs):
        return xs[:k], xs[k:]
    if len(xs) <= 5:
        a = sorted(xs, key=key)
        return a[:k], a[k:]
    med = [sorted(xs[i:i+5], key=key)[2] for i in range(0, len(xs)-4, 5)]
    a, _ = split_at(med, (len(med)+1)//2, key)
    p = max(a, key=key)
    low, high = [], []
    pivot = key(p)
    for x in xs:
        if x != p:
            (low if key(x) < pivot else high).append(x)
    if k <= len(low):
        a, b = split_at(low, k, key)
        return a, b + [p] + high
    a, b = split_at(high, k-len(low)-1, key)
    return low + [p] + a, b


def sample(t, g, key, cert):
    cs = tuple(sample(c, g, key, cert) for c in t.children)
    reps = []
    for i in range(0, len(t.xs), 4*g):
        rest = list(t.xs[i:i+4*g])
        tail = []
        while rest:
            group, rest = split_at(rest, min(g, len(rest)), key)
            y = min(group, key=key)
            reps.append(y)
            cert[y] = tail + [y]
            tail = [x for x in group if x != y]
    lo = t.lo // g
    hi = sum(c.live for c in cs) + len(reps) - lo - (t.live+g-1)//g
    return Node(cs, tuple(reps), lo, hi)


def batches(t):
    return 1 + sum(map(batches, t.children))


class Local(Solver):
    def solve(self, t, g=None, sign=1):
        assert t.live == 0
        if g is None:
            g = max(1, t.n.bit_length())
        assert g > 0
        if 2*t.rejects < t.n:
            return set(t.labels()) - self.solve(reverse(t), g, -sign)

        def rank(u):
            order = sorted(u.labels(), key=cmp_to_key(lambda x, y: sign*self.compare(x, y)))
            return dict(zip(order, range(len(order)))).__getitem__

        h = batches(t)
        if t.n < 16*g*h:
            return set(evaluate(t, rank(t))[2])
        self.passes += 1
        cert = {}
        small = sample(t, g, cmp_to_key(lambda x, y: sign*self.compare(x, y)), cert)
        rejected = evaluate(small, rank(small))[0]
        marked = {x for y in rejected for x in cert[y]}
        assert g*small.n <= t.n + g*h and 8*len(marked) >= t.n
        return self.solve(prune(t, marked), g, sign)
