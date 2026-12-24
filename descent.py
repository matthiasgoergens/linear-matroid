"""One chain of sparse samples per pruning round. See DESCENT.md."""
from functools import cmp_to_key
from two_sided import Node, Solver, batch, evaluate, prune, reverse


def eighth(t, key, cert):
    children = tuple(eighth(c, key, cert) for c in t.children)
    xs = sorted(t.xs, key=key)
    for i in range(0, len(xs), 8):
        cert[xs[i]] = xs[max(0, i-7):i+1]
    reps = tuple(xs[::8])
    lo = t.lo // 8
    hi = sum(c.live for c in children) + len(reps) - lo - (t.live+7)//8
    return Node(children, reps, lo, hi)


class Descent(Solver):
    def __init__(self, weights):
        super().__init__(weights, 2304)
        self.rounds = []

    def mark(self, t, sign=1):
        """No orientation changes, even for a minority of minimum pops."""
        B = self.B
        u = t
        levels = []
        while u.n > B:
            cache = {}

            def cmp(x, y):
                if x == y:
                    return 0
                if (x, y) not in cache:
                    cache[x, y] = sign*self.compare(x, y)
                    cache[y, x] = -cache[x, y]
                return cache[x, y]

            key = cmp_to_key(cmp)
            cert = {}
            v = eighth(batch(u, B, key), key, cert)
            assert 4*v.n <= u.n
            levels.append((u, B, cert))
            B *= 2
            u = v
        self.rounds.append([s.n for s, _, _ in levels] + [u.n])
        assert u.n**3 <= self.B**2*t.n
        order = sorted(u.labels(), key=cmp_to_key(lambda x, y: sign*self.compare(x, y)))
        marked = set(evaluate(u, dict(zip(order, range(u.n))).__getitem__)[0])
        for s, b, witnesses in reversed(levels):
            marked = {x for y in marked for x in witnesses[y]}
            assert b*(s.rejects-len(marked)) <= 576*s.n
        return marked

    def solve(self, t):
        assert t.live == 0
        chosen = set()
        while t.n:
            flip = 2*t.rejects < t.n
            if flip:
                t = reverse(t)
            marked = self.mark(t, -1 if flip else 1)
            assert 4*len(marked) >= t.n
            t = prune(t, marked)
            if flip:
                chosen.update(marked)
                t = reverse(t)
        return chosen


def weighted(t, g, key, cert):
    """Separate one-pass experiment. Expand multiplicities structurally.
    This is not an input for the distinct-label recursive solver."""
    from local_pivots import split_at
    assert g >= 1
    cs = tuple(weighted(c, g, key, cert) for c in t.children)
    copies = []
    for i in range(0, len(t.xs), 4*g):
        rest = list(t.xs[i:i+4*g])
        width = (len(rest)+3)//4
        tail = []
        while rest:
            group, rest = split_at(rest, min(width, len(rest)), key)
            y = min(group, key=key)
            cert[y] = tail + [y]
            copies.extend([y]*len(group))
            tail = [x for x in group if x != y]
    return Node(cs, tuple(copies), t.lo, t.hi)
