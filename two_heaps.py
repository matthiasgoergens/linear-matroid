"""Deterministic two-heap comparison algorithm from TWO_HEAPS.md.

Each label occurs once. less(x,y) is the only weight operation and must
give a strict total order. Use W(x), D(x), meld(a,b), cap(a,k), promote(a,q).
This is a comparison prototype, with deliberately simple local simulations.
"""
from dataclasses import dataclass, field


@dataclass(frozen=True)
class Node:
    op: str
    items: tuple = ()
    kids: tuple = ()
    arg: int = 0
    n: int = field(init=False)
    r: int = field(init=False)

    def __post_init__(self):
        n = len(self.items) + sum(c.n for c in self.kids)
        r = sum(c.r for c in self.kids)
        assert self.arg >= 0
        if self.op == 'W':
            r = n
        elif self.op == '-':
            r = min(r, self.arg)
        elif self.op == '+':
            r = min(n, r + self.arg)
        else:
            assert self.op in ('D', 'm')
        object.__setattr__(self, 'n', n)
        object.__setattr__(self, 'r', r)

    def labels(self):
        yield from self.items
        for child in self.kids:
            yield from child.labels()


def W(x):
    return Node('W', (x,))


def D(x):
    return Node('D', (x,))


def meld(a, b):
    return Node('m', kids=(a, b))


def cap(a, k):
    return Node('-', kids=(a,), arg=k)


def promote(a, q):
    return Node('+', kids=(a,), arg=q)


def dual(a):
    if not a.kids:
        return Node('D' if a.op == 'W' else 'W', a.items)
    if a.op == 'm':
        return meld(*(dual(c) for c in a.kids))
    c, = a.kids
    if a.op == '-':
        return promote(dual(c), c.r-a.r)
    return cap(dual(c), c.n-a.r)


def contract(a, chosen):
    """Return the contracted expression and the rank of chosen in a."""
    if not a.kids:
        rest = Node(a.op, tuple(x for x in a.items if x not in chosen))
        return rest, a.r-rest.r
    if a.op == 'm':
        (l, i), (r, j) = (contract(c, chosen) for c in a.kids)
        return meld(l, r), i+j
    c, = a.kids
    rest, rank = contract(c, chosen)
    if a.op == '-':
        return cap(rest, max(0, a.arg-rank)), min(rank, a.arg)
    used = min(a.arg, c.n-rest.n-rank)
    return promote(rest, a.arg-used), rank+used


def local(a, pos):
    """Only address ranks in the caller's local sorted list."""
    if not a.kids:
        return (set(a.items), set()) if a.op == 'W' else (set(), set(a.items))
    w, d = local(a.kids[0], pos)
    if a.op == 'm':
        u, v = local(a.kids[1], pos)
        return w | u, d | v
    transfer(w, d, a.op, a.arg, pos)
    return w, d


def transfer(w, d, op, arg, pos):
    if op == '-':
        move = sorted(w, key=pos.__getitem__)[arg:]
        d.update(move)
        w.difference_update(move)
    else:
        move = sorted(d, key=pos.__getitem__)[:arg]
        w.update(move)
        d.difference_update(move)


class Solver:
    def __init__(self, less):
        self.less = less
        self.comparisons = self.calls = self.flips = 0
        self.B = 1024

    def ordered(self, labels, rev):
        def sort(xs):
            if len(xs) < 2:
                return xs
            mid = len(xs)//2
            l, r = sort(xs[:mid]), sort(xs[mid:])
            z = []
            i = j = 0
            while i < len(l) and j < len(r):
                self.comparisons += 1
                if self.less(l[i], r[j]) != rev:
                    z.append(l[i])
                    i += 1
                else:
                    z.append(r[j])
                    j += 1
            return z + l[i:] + r[j:]
        return {x: i for i, x in enumerate(sort(list(labels)))}

    def pack(self, a, rev):
        def fresh(base, op, xs):
            return meld(base, Node(op, tuple(xs))) if xs else base

        def close(base, steps):
            if not steps:
                return base
            pos = self.ordered((x for c in steps if c.op == 'm'
                                for child in c.kids if child.n <= self.B
                                for x in child.labels()), rev)
            path = [(c.op, local(next(z for z in c.kids if z.n <= self.B), pos)
                     if c.op == 'm' else c.arg) for c in steps]
            # Dummies are ordered solely by integer tags, never by the oracle.
            win = [object() for _ in range(base.r)]
            lose = [object() for _ in range(base.n-base.r)]

            def corner(early_w, early_d):
                ranks = dict(pos)
                for bag, early in ((win, early_w), (lose, early_d)):
                    ranks.update(dict.fromkeys(bag, -1 if early else len(pos)))
                w, d = set(win), set(lose)
                for op, arg in path:
                    if op == 'm':
                        w.update(arg[0])
                        d.update(arg[1])
                    else:
                        transfer(w, d, op, arg, ranks)
                return w.intersection(pos), sum(ranks[x] < 0 for x in w)

            b, _ = corner(False, False)
            u, q = corner(False, True)
            c, k = corner(True, True)
            assert c <= u <= b
            z = fresh(base, 'W', (x for x in pos if x in u and x not in c))
            z = fresh(z, 'D', (x for x in pos if x in b and x not in u))
            z = cap(promote(z, q), k)
            z = fresh(z, 'W', (x for x in pos if x in c))
            return fresh(z, 'D', (x for x in pos if x not in b))

        def visit(t):
            big = [z for z in t.kids if z.n > self.B]
            if not big:
                assert t.n <= 2*self.B
                pos = self.ordered(t.labels(), rev)
                w, _ = local(t, pos)
                z = Node('W', tuple(x for x in pos if x in w))
                return fresh(z, 'D', (x for x in pos if x not in w)), [], 0
            if len(big) == 2:
                return meld(*(finish(c) for c in big)), [], 0
            base, path, count = visit(big[0])
            path.append(t)
            count += t.n-big[0].n
            if count >= self.B:
                return close(base, path), [], 0
            return base, path, count

        def finish(t):
            z, path, _ = visit(t)
            return close(z, path)
        return finish(a)

    @staticmethod
    def group(t, windows):
        """Return representative expression plus exact padded size and rank."""
        if not t.kids:
            for i in range(0, t.n, 4):
                windows[t.items[i]] = t.items[max(i-3, 0):i+1]
            z = Node(t.op, t.items[::4])
            return z, 4*z.n, 4*z.r
        z, n, r = Solver.group(t.kids[0], windows)
        if t.op == 'm':
            b, m, s = Solver.group(t.kids[1], windows)
            return meld(z, b), n+m, r+s
        if t.op == '+':
            return promote(z, t.arg//4), n, min(n, r+t.arg)
        p = max(0, r-t.arg)
        return cap(z, max(0, z.r-(p+3)//4)), n, r-p

    def solve(self, a, rev=False):
        self.calls += 1
        if a.n <= self.B:
            return local(a, self.ordered(a.labels(), rev))[0]
        flip = 2*a.r < a.n
        self.flips += flip
        t = dual(a) if flip else a
        direction = rev != flip
        windows = {}
        sample, _, _ = self.group(self.pack(t, direction), windows)
        reps = self.solve(sample, direction)
        chosen = {x for y in reps for x in windows[y]}
        rest, rank = contract(t, chosen)
        assert rank == len(chosen)
        assert 6*(sample.n+rest.n) <= 5*t.n
        result = chosen | self.solve(rest, direction)
        return set(a.labels()) - result if flip else result
