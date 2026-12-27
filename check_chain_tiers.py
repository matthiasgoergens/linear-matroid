"""Small checks of hidden-list gaps, mass updates and tier fixings."""
from itertools import permutations, product
from math import factorial, prod
from fractions import Fraction
from random import Random
from check_boundary import greedy


def sample_gaps():
    n = 6
    count = 0
    for word in product(range(3), repeat=n):
        lists = [[i for i,c in enumerate(word) if c == j] for j in range(3)]
        for mask in product(range(2), repeat=n):
            p = [sum(mask[:i+1]) for i in range(n)]
            for stride in [1,2,3]:
                for row in lists:
                    counts = [0]*(sum(mask)+1)
                    for j,x in enumerate(row):
                        if not any(mask[y] for y in row[max(0,j-stride):j+1]) and j>=stride:
                            continue
                        a = max([p[y] for y in row[:j+1] if mask[y]],default=0)
                        b = min([p[y]-1 for y in row[j+1:] if mask[y]],default=sum(mask))
                        assert a <= p[x] <= b
                        for i in range(a,b+1):
                            counts[i] += 1
                    assert max(counts) <= stride+1
            count += 1
    return count


def update():
    chains = [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
    mass = [Fraction(1,3)]*3
    for sample in [(0,1,2),(1,2),(0,1,2,3)]:
        def prob(row,order):
            lengths = [len(set(c)&set(order)) for c in row]
            if any([i for i in order if i in c] != sorted(i for i in order if i in c) for c in row):
                return 0
            return Fraction(prod(factorial(i) for i in lengths),factorial(len(order)))
        def mixture(order):
            return sum(m*prob(row,order) for m,row in zip(mass,chains))
        assert sum(mixture(seq) for seq in permutations(sample)) == 1
        q = mixture(sample)
        before = mass
        mass = [m*prob(row,sample)/q for m,row in zip(before,chains)]
        assert mass[0]*q*2**len(sample)>=before[0]


def tiers():
    rng = Random(823)
    carried = 0
    for _ in range(1000):
        n = rng.randrange(1,60)
        order = rng.sample(range(n),n)
        cols = [rng.randrange(1<<rng.randrange(1,30)) for _ in order]
        stage = [rng.randrange(6) for _ in order]
        fixed = set()
        live = set(order)
        for j in range(6):
            light = [v for v in order if v in live and stage[v]<=j]
            heavy = live-set(light)
            yes = greedy(cols,fixed|heavy,light)
            maybe = greedy(cols,fixed,light)
            assert yes<=maybe and len(maybe-yes)<=len(heavy)
            fixed.update(yes)
            live = heavy|(maybe-yes)
            carried += len(maybe-yes)
        assert not live and fixed==greedy(cols,set(),order)
    return carried


if __name__ == "__main__":
    update()
    print(sample_gaps(),"sample cases,",tiers(),"carry occurrences in 1000 tier scans")
