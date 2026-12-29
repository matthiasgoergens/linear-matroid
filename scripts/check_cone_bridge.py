"""Exhaust the hidden-minor construction on all matroids up to three labels."""
from itertools import combinations, permutations
from check_drop_merge import bits, subsets
from check_shore_layers import square_cover


def rank_axioms(f, full):
    for a,r in f.items():
        free = list(bits(full ^ a))
        for x in free:
            assert f[a | x] - r in (0,1)
        for x,y in combinations(free,2):
            assert f[a | x] + f[a | y] >= r + f[a | x | y]


def check(n, f):
    unit = (1 << n)-1
    k = n-f[unit]
    w,b,t = unit,unit << n,unit << (2*n)
    z = ((1 << k)-1) << (3*n)
    full = w | b | t | z
    def value(a):
        u,v = (a & b) >> n,(a & t) >> (2*n)
        d = (a & w) | (u & v)
        return (u | v).bit_count()+min(d.bit_count()+(a & z).bit_count(), f[d]+k)
    g = {a:value(a) for a in subsets(full)}
    rank_axioms(g, full)
    assert g[w | b] == g[full] == 2*n
    ideals = {a:r for a,r in g.items() if not a & z or
              (a & t == t and ((a & z) >> (3*n)) & (1+((a & z) >> (3*n))) == 0)}
    assert square_cover(ideals,t | z)
    for x in bits(t):
        support = sum(y for y in bits(w | b) if g[((w | b) ^ y) | x] == 2*n)
        assert support == (x >> n) | (x >> (2*n))
    for a in subsets(unit):
        assert g[t | z | a] == n+k+f[a]
    for pi in permutations(bits(unit)):
        a = 0
        for x in pi:
            assert g[t | z | a | x]-g[t | z | a] == f[a | x]-f[a]
            a |= x


if __name__ == '__main__':
    count = 0
    for n in range(1,4):
        full = (1 << n)-1
        for r in range(n+1):
            layer = [a for a in subsets(full) if a.bit_count() == r]
            for size in range(1,len(layer)+1):
                for bases in combinations(layer,size):
                    f = {a:max((a & s).bit_count() for s in bases) for a in subsets(full)}
                    # Every nonempty equicardinal family here is a basis family.
                    rank_axioms(f, full)
                    check(n, f)
                    count += 1
    print(count, 'matroids checked')
