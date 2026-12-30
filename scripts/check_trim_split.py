"""Check trimming on every split, first sample and retained flat of small matroids."""
from random import Random
from check_boundary import greedy
from check_batch_repair import vamos
from check_split_sample import subsets
from check_peel_sample import profile


def check(n,rank,rng):
    E = frozenset(range(n))
    sets = list(subsets(E))
    r = {s:rank(set(s)) for s in sets}
    order = rng.sample(range(n),n)

    def solve(S):
        W = frozenset()
        for x in order:
            if x in S and r[W|{x}]>r[W]:
                W = W|{x}
        return W

    answers = {s:solve(s) for s in sets}
    def deficit(X,Y):
        return r[X]-len(answers[X|Y]&X)

    # First b with all cocircuits of the restriction of size <= b.
    bound = {}
    for X in sets:
        p = profile(X,lambda T:len(T)+r[X-T]-r[X])
        bound[X] = p.index(0)+1 if p else 1
    trials = tight = 0
    for X in sets:
        for T in subsets(X):
            assert bound[T]<=bound[X]
            k = r[X]-r[T]
            flat = all(r[T|{x}]>r[T] for x in X-T)
            if flat:
                assert len(X-T)<=k*bound[X]
            for Y in subsets(E-X):
                j = deficit(X,Y)
                z = deficit(T,Y)
                assert j<=z+k
                trials += 1
                W = X&answers[X|Y]
                if W<=T and r[T]==len(W):
                    assert z==0
                if flat and T==frozenset(x for x in X if r[W|{x}]==r[W]):
                    assert z==0 and k==j
                    tight += 1
    assert tight==3**n
    return trials,tight


if __name__=='__main__':
    rng = Random(48932)
    results = [check(8,vamos,rng)]
    for _ in range(16):
        cols = [rng.randrange(16) for _ in range(7)]
        results.append(check(7,lambda S:len(greedy(cols,(),S)),rng))
    print(sum(t for t,_ in results),'deletions,',sum(t for _,t in results),'canonical flats')
