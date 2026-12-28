"""Check pair-rank reductions against greedy, including one-loop pairs."""
from itertools import permutations
from random import Random

rng = Random(927)


def greedy(rank, order):
    mask = ans = 0
    for i in order:
        new = mask | 1 << i
        if rank(new) > rank(mask):
            ans |= 1 << i
        mask = new
    return ans


def pairmask(j):
    return 3 << (2*j)


def rejects(rank, order, h):
    m = len(order)//2
    pos = {x: i for i, x in enumerate(order)}
    candidates = []
    for j in range(m):
        base = sum(pairmask(k) for k in [k for k in range(m) if k != j][:h])
        a, b = 2*j, 2*j+1
        weak = [x for x in (a,b) if rank(base | 1 << x) == rank(base)]
        assert len(weak) <= 1
        candidates.append(weak[0] if weak else max((a,b), key=pos.get))
    return sum(1 << x for x in sorted(candidates, key=pos.get)[h:])


def check(rank, h, orders, hidden=None):
    m = 4*h
    full = (1 << (2*m))-1
    def dual(s):
        return s.bit_count()+rank(s ^ full)-m
    for s in range(1 << m):
        x = sum(pairmask(j) for j in range(m) if s >> j & 1)
        j = s.bit_count()
        assert rank(x) == dual(x) == min(m, 2*j, j+h)
    if h == 1:
        for s in range(full+1):
            for i in range(2*m):
                a = rank(s | 1 << i)-rank(s)
                assert a in (0,1)
                for j in range(2*m):
                    t = s | 1 << j
                    assert rank(t | 1 << i)-rank(t) <= a
    for order in orders:
        win = greedy(rank, order)
        no = rejects(rank, order, h)
        yes = rejects(dual, order[::-1], h)
        assert not no & win and yes & win == yes
        assert (no | yes).bit_count() == 6*h
        if hidden:
            c, d = hidden
            assert (yes, no) == (c,d)


def instance(h):
    # B paired with C, A with D, remaining C with D.
    core = [2*i for i in range(2*h)]
    c = sum(1 << (i+1) for i in core[:h]) | sum(1 << (2*j) for j in range(2*h,4*h))
    d = sum(1 << (i+1) for i in core[h:]) | sum(2 << (2*j) for j in range(2*h,4*h))
    cols = [1 << j for j in range(h)] + [rng.randrange(1 << h) for _ in range(h)]
    def orig(s):
        span = {0}
        for i, col in zip(core, cols):
            if s >> i & 1:
                span |= {x ^ col for x in span}
        return len(span).bit_length()-1
    def rank(s):
        u = sum(bool(s & pairmask(j)) for j in range(4*h))
        return min(4*h, s.bit_count(), u+h, 3*h+orig(s)+(s & d).bit_count())
    for t in range(1 << (2*h)):
        x = sum(1 << i for j, i in enumerate(core) if t >> j & 1)
        assert rank(c | x) == 3*h+orig(x)
    def labels(s):
        return [x for x in range(8*h) if s >> x & 1]
    check(rank, h, [labels(c)+rng.sample(core,len(core))+labels(d) for _ in range(60)], (c,d))
    check(rank, h, [rng.sample(range(8*h),8*h) for _ in range(100)])


def weak(s):
    return min(1,(s & 85).bit_count()) + min(3,(s & 170).bit_count())


if __name__ == '__main__':
    check(weak, 1, permutations(range(8)))
    for h in (1,2,3):
        for _ in range(4):
            instance(h)
    print('40320 weak-pair orders and 1920 embedded orders passed')
