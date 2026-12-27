"""Contract parts of private blocks and check prices after adding public dummies."""
from random import Random
from functools import cache


def subsets(whole):
    mask = whole
    while True:
        yield mask
        if not mask:
            return
        mask = (mask-1) & whole


def check(rng):
    n, h = rng.randint(3, 8), rng.randint(1, 4)
    m = rng.randint(1, 4)
    blocks = [0]*m
    for i in range(n):
        blocks[rng.randrange(m)] |= 1 << i
    owner = [next(b for b,B in enumerate(blocks) if B >> i & 1) for i in range(n)]
    private = [rng.randint(0, B.bit_count()) for B in blocks]
    elig = [rng.randrange(1 << h) for _ in range(n)]
    cap = [rng.randint(0, 2) for _ in range(h)]
    states = range(1 << h)
    outside = [sum(1 << i for i in range(n) if elig[i] & ~z) for z in states]

    def local(b, X, z):
        Y = X & blocks[b]
        return min(Y.bit_count(), private[b] + (outside[z] & Y).bit_count())

    @cache
    def total(X,z):
        return (sum(local(b,X,z) for b in range(m)) +
                sum(c for j,c in enumerate(cap) if z >> j & 1))

    @cache
    def rank(X):
        return min(total(X,z) for z in states)

    def greatest(X):
        z = 0
        for t in states:
            if total(X,t) == rank(X):
                z |= t
        assert total(X,z) == rank(X)
        return z

    def pref(i):
        return (1 << i)-1
    G = sum(1 << i for i in range(n) if rank(pref(i+1)) > rank(pref(i)))
    # Find a matching giving the global supporting vectors.
    flow = [[0]*h for _ in blocks]
    def place(i):
        if i == n:
            return True
        if not G >> i & 1:
            return place(i+1)
        b = owner[i]
        if private[b]:
            private[b] -= 1
            ok = place(i+1)
            private[b] += 1
            if ok:
                return True
        for j in range(h):
            if cap[j] and elig[i] >> j & 1:
                cap[j] -= 1
                flow[b][j] += 1
                ok = place(i+1)
                cap[j] += 1
                if ok:
                    return True
                flow[b][j] -= 1
        return False
    assert place(0)
    cases = ghosts = 0
    for l in range(n):
        for r in range(l+1,n+1):
            A,D = pref(l),pref(r)
            live = D ^ A
            s,t = greatest(A),greatest(D)
            assert not s & ~t
            touched = [b for b,B in enumerate(blocks) if live & B]
            J = 0
            for b in touched:
                for i in range(l):
                    bit = 1 << i
                    if local(b,J|bit,s) > local(b,J,s):
                        J |= bit
            ghosts += J.bit_count()
            candidates = list(subsets(t^s))
            assert len(set(candidates)) == 1 << (t^s).bit_count()
            for j in range(h):
                if (t^s) >> j & 1:
                    assert sum(row[j] for row in flow) == cap[j]
            for z in candidates:
                for b in touched:
                    u = sum(w for j,w in enumerate(flow[b]) if z >> j & 1)
                    for Y in subsets((J|live) & blocks[b]):
                        assert local(b,Y,s|z) + u >= (Y & (J | (G&live))).bit_count()
                        cases += 1
            fixed = A & ~sum(blocks[b] for b in touched)
            for X in subsets(live):
                assert min(total(fixed | J | X,s|z) for z in candidates) == rank(A|X)
    return cases, ghosts


if __name__ == '__main__':
    rng = Random(9273)
    data = [check(rng) for _ in range(400)]
    print(sum(a for a,_ in data), 'support checks and', sum(b for _,b in data),
          'dummy occurrences across all windows of 400 instances passed')
