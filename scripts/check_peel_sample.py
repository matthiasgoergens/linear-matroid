"""Exact fair-coin tails for circuit peeling, on both orientations of every split."""
from collections import Counter
from math import comb
from random import Random
from check_split_sample import subsets
from check_boundary import greedy
from check_batch_repair import vamos


def profile(E, rank):
    # Maximum nullity of a restriction with no circuit of size <= b.
    sets = list(subsets(E))
    girth = {}
    for S in sets:
        girth[S] = min([girth[S-{x}] for x in S] +
                       [len(S) if rank(S)<len(S) else len(E)+1])
    return [max(len(S)-rank(S) for S in sets if girth[S]>b)
            for b in range(1,len(E)+1)]


def binom(m, den):
    return [comb(m,i)*(den-1)**(m-i) for i in range(m+1)]


def check(n, rank, order):
    E = frozenset(range(n))
    sets = list(subsets(E))
    r = {s:rank(set(s)) for s in sets}

    def deficit(X,S):
        W = X-S
        d = r[X]-r[W]
        for x in order:
            if x in S and r[W|{x}]>r[W]:
                W = W|{x}
                d -= x in X
        return d

    cases = 0
    for X in sets:
        d = deficit(X,E)
        if not d:
            continue
        left = profile(X,lambda S:len(S)+r[X-S]-r[X])
        right = profile(E-X,lambda S:r[X|S]-r[X])
        hist = Counter(deficit(X,S) for S in sets)
        for F,L in [(left,right),(right,left)]:
            for i,u in enumerate(F,1):
                m = max(0,d-u)
                for k,v in enumerate(L,1):
                    if m<=v:
                        continue
                    den = 1 << ((i+k)*m)
                    law = Counter()
                    for j,w in enumerate(binom(m,1<<i)):
                        b = max(0,j-v)
                        for z,t in enumerate(binom(b,1<<k)):
                            law[z] += w*t*(1<<(k*(m-b)))
                    assert sum(law.values()) == den
                    for h in range(1,m-v+1):
                        assert den*sum(w for z,w in hist.items() if z>=h) >= (
                            (1<<n)*sum(w for z,w in law.items() if z>=h))
                        cases += 1
    return cases


def dense(m):
    unit = [1<<i for i in range(m)]
    cols = unit+[x^((1<<m)-1) for x in unit]
    assert all(x.bit_count()==m-1 for x in cols[m:])
    def rank(S):
        r = len(greedy(cols,(),S))
        pairs = sum(i in S and i+m in S for i in range(m))
        assert abs(len(S)-r-pairs)<=1
        return r
    return profile(frozenset(range(2*m)),rank)[3]


if __name__ == '__main__':
    rng = Random(738)
    total = check(8,vamos,rng.sample(range(8),8))
    for _ in range(32):
        cols = [rng.randrange(16) for _ in range(7)]
        total += check(7,lambda S:len(greedy(cols,(),S)),rng.sample(range(7),7))
    deficits = [dense(m) for m in range(5,9)]
    assert max(deficits)<=2
    print(total,'positive two-stage tail checks. Dense family residuals:',deficits)
