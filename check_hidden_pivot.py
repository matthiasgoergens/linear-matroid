"""Exhaustive small graphic examples, using exact integer probabilities."""
from itertools import permutations, product
from fractions import Fraction as Q
from collections import Counter
from check_boundary import greedy


def check(m):
    # Edges of paths s-a-b-t and b-s-t-a. Omit a-b in block zero.
    blocks, choices, columns = [], [], []
    for i in range(m):
        s, a, b, t = range(3*i, 3*i+4)
        edges = [(s,a),(b,t),(b,s),(s,t),(t,a)]
        if i:
            edges.append((a,b))
        indices = tuple(range(len(columns), len(columns)+len(edges)))
        columns.extend((1 << x) | (1 << y) for x, y in edges)
        blocks.append(indices)
        first = [indices[:2]+(j,) for j in (indices[5:] if i else indices[2:5])]
        choices.append(first + [indices[2:5]] * len(first))
    y = len(columns)
    columns.append(1 | (1 << (3*m)))
    e = set(range(y+1))
    tree = set().union(*(c[0] for c in choices[1:]), blocks[0][:2], {y})
    for t in (tree, e-tree):
        assert len(greedy(columns, (), t)) == len(t) == 3*m
    states = Counter()
    totals = Counter()
    outcomes = Counter()
    good = 0
    for ts in product(*choices):
        for perm in permutations(range(m)):
            log = [x for i in perm for x in ts[i]+tuple(sorted(set(blocks[i])-set(ts[i])))]
            base = set(greedy(columns, (), log))
            assert base == set().union(*ts)
            i = perm[-1]
            cut = len(log)-len(blocks[i])
            for state, order in [(None, log+[y]), (i, log[:cut]+[y]+log[cut:])]:
                g = set(greedy(columns, (), order))
                assert (y in g) == (state is not None)
                if state is None:
                    assert g == base
                else:
                    assert len(base-g) == 1 and (base-g) <= set(blocks[i])
                for j, block in enumerate(blocks):
                    assert all((order.index(y) < order.index(x)) == (j == state)
                               for x in block)
                states[state] += 1
                totals.update(g)
                outcomes.update((state, x) for x in g)
                # Either of two edges from different trees in a full block.
                l, r = blocks[1][0], blocks[1][2]
                good += int(min((l,r), key=order.index) in g)
    n = sum(states.values())
    assert Q(good,n) >= 1-Q(1,2*m)
    p = [Q(totals[x],n) for x in range(y+1)]
    assert p[y] == Q(1,2) and all(Q(1,4) <= a <= Q(3,4) for a in p)
    best = 0
    for mask in range(1, 1 << m):
        hits = [i for i in range(m) if (mask >> i) & 1]
        cells = [[i] for i in hits] + [[i for i in states if i not in hits]]
        gain = Q(0)
        for cell in cells:
            weight = sum(states[i] for i in cell)
            for x in e:
                q = Q(sum(outcomes[i,x] for i in cell), weight)
                gain += Q(weight,n) * (q-p[x])**2
        d = len(hits)
        cost = d-Q(d*(d-1),4*m)
        assert m*gain <= 2*cost
        best = max(best,gain/cost)
    print(f'{m} blocks: {n} orders with multiplicity, best pivot rate {best}')


if __name__ == '__main__':
    for m in range(2,6):
        check(m)
