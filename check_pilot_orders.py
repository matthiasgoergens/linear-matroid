"""Enumerate adaptive records, surrogate extensions and the overlap entropy."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import log2
from check_block_anchor import scan


def entropy(masses):
    return -sum(float(p)*log2(float(p)) for p in masses)


def test():
    cols = [1,2,4,3,5,6]
    orders = list(permutations(range(len(cols))))
    before = [{(x,y) for j,y in enumerate(o) for x in o[:j]} for o in orders]
    count = Counter()
    constraints = {}
    for o,lt in zip(orders,before):
        basis = scan(cols,o)
        table = {}
        for x in set(o)-basis:
            row = [y for y in basis if len(scan(cols,(basis-{y})|{x})) == len(basis)]
            table[x] = max(row,key=o.index)
        answers,flags = [],[]
        edges = set()
        for step,x in enumerate((3,4,5,3)):
            anchor = (step+sum(answers))%3
            bit = (x,anchor) in lt
            answers.append(bit)
            edges.add((x,anchor) if bit else (anchor,x))
            # Two groups divided by the chosen anchor. A partner equal
            # to the anchor itself never lies strictly in either bracket.
            y = table.get(x)
            hit = y is not None and y != anchor and ((y,anchor) in lt) == bit
            flags.append(hit)
            if hit:
                edges.add((y,anchor) if bit else (anchor,y))
        msg = tuple(sorted(table.items())),tuple(flags)
        w = msg,tuple(answers)
        assert constraints.setdefault(w,edges) == edges and edges <= lt
        count[w] += 1 + 2*((0,4) in lt)
    N = sum(count.values())
    masses = Counter()
    replay = {}
    joint = []
    ratio = 0
    overlap = Counter()
    for w,num in count.items():
        valid = [i for i,lt in enumerate(before) if constraints[w] <= lt]
        p = Fraction(num,N)
        ratio += float(p)*log2(float(p*len(orders)/len(valid)))
        for i in valid:
            assert replay.setdefault((i,w[0]),w) == w
            masses[i] += p/len(valid)
            joint.append(p/len(valid))
            overlap[i] += 1
    assert sum(masses.values()) == 1
    correction = entropy(joint)-entropy(masses.values())
    deficit = log2(len(orders))-entropy(masses.values())
    assert abs(deficit-ratio-correction) < 1e-9
    assert correction > 0 and max(overlap.values()) > 1
    print(len(count), 'records,',len(joint),'valid pairs, max overlap',
          max(overlap.values()), 'deficit, ratio, correction:',deficit,ratio,correction)


if __name__ == '__main__':
    test()
