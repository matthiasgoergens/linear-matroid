"""Exhaust all samples on small polymatroids represented by binary subspaces."""
from collections import Counter
from random import Random

rng = Random(7118)
stats = Counter()


def bits(mask):
    while mask:
        a = mask & -mask
        yield a
        mask ^= a


def subs(mask):
    a = mask
    while True:
        yield a
        if not a:
            return
        a = (a-1) & mask


def check(n):
    full = (1 << n)-1
    dim = rng.randrange(1, n+1)
    span = [{0}]
    for _ in range(n):
        cols = [rng.randrange(1 << dim) for _ in range(rng.randrange(1, 5))]
        sp = {0}
        for c in cols:
            sp |= {v ^ c for v in sp}
        span += [{v ^ u for v in s for u in sp} for s in span]
    f = [len(s).bit_length()-1 for s in span]

    def rank(mask, q):
        return min(f[a]+q*(mask ^ a).bit_count() for a in subs(mask))

    G = old = tight = 0
    layers = []
    for x in bits(full):
        prefix = 2*x-1
        value = rank(prefix, 1)
        if value > old:
            G |= x
        old = value
        opt = 0
        for a in subs(prefix):
            if f[a]+(prefix ^ a).bit_count() == value:
                opt |= a
        assert opt & tight == tight
        assert (opt & G).bit_count() == f[opt]
        if opt != tight:
            layers.append((tight, (opt ^ tight) & G))
            tight = opt
    if tight != full:
        layers.append((tight, full ^ tight))
    stats['layers'] += len(layers)
    if len(layers) > 1 and any(x < y for i, (_, w) in enumerate(layers)
                               for x in bits(w) for _, v in layers[:i] for y in bits(v)):
        stats['interleaved'] += 1

    chains = []
    for prev, w in layers:
        local = [[x] for x in bits(w)]

        def valid(lists):
            return all(f[prev | a]-f[prev] >= sum(
                max((j for j, x in enumerate(c, 1) if x & a), default=0)
                for c in lists) for a in subs(w))

        assert valid(local)
        for _ in range(10):
            if len(local) < 2:
                break
            i, j = rng.sample(range(len(local)), 2)
            candidate = [c for k, c in enumerate(local) if k not in (i, j)]
            candidate.append(local[i]+local[j])
            if valid(candidate):
                local = candidate
        chains += local
    stats['nontrivial'] += sum(len(c)>1 for c in chains)
    for q in (1, 2, 4, 8):
        ranks = [rank(a, q) for a in range(full+1)]
        errors = 0
        moments = [0]*len(chains)
        for S in subs(full):
            stats['samples'] += 1
            mass = (q-1)**(n-S.bit_count())
            missed = extra = 0
            for x in bits(S):
                gain = ranks[S & (2*x-1)] - ranks[S & (x-1)]
                if x & G:
                    missed += q-gain
                else:
                    extra += gain
            total = 0
            for j, c in enumerate(chains):
                peak = 0
                for x in reversed(c):
                    peak = max(0, peak + q*bool(x & S) - 1)
                total += peak
                moments[j] += mass*peak**2
            assert missed <= total
            assert extra + q*(G & S).bit_count() <= G.bit_count()+total
            errors += mass*(extra+missed)
        assert all(v <= q**n*(q-1)*len(c) for v, c in zip(moments, chains))
        assert errors**2 <= 4*q**(2*n)*(q-1)*len(chains)*G.bit_count()


if __name__ == '__main__':
    for _ in range(300):
        check(rng.randrange(3, 9))
    assert stats['interleaved'] and stats['nontrivial']
    print(stats)
