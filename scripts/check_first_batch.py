"""Check the interval recursion on rank tables and the sample bound by counting."""
from itertools import permutations
from math import comb, isqrt
from random import Random
from check_batch_repair import scan, vamos
from check_release_context import subsets, greedy


def descend(rank, order, J, s, b):
    live = [x for x in order if x in J]
    C = frozenset()
    target = b*s
    def nullity(seq, c):
        return len(seq) - rank(c.union(seq)) + rank(c)
    while len(live) >= 2*target:
        mid = len(live)//2
        left, right = live[:mid], live[mid:]
        if len(left) <= b*nullity(left, C):
            live = left
        else:
            C = C.union(left)
            live = right
        assert len(live) <= b*nullity(live, C)
    losers = set(live)-scan(rank,C,live)
    assert len(losers) >= s
    assert losers.isdisjoint(scan(rank, frozenset(), order))


def check(rank, order):
    D = list(subsets(order))
    count = 0
    for b in (2, 3):
        for s in range(1, len(order)//b+1):
            choices = [J for J in D if len(J) >= b*s and len(J) <= b*(len(J)-rank(J))]
            if choices:
                descend(rank, order, min(choices, key=lambda x: (-len(x),sorted(x))), s, b)
                count += 1
    return count


def sample(n,s,a):
    k = isqrt(n*s-1)+1
    m = 8*a*k
    assert m < n
    # Worst placement consistent with the two counts alone has all
    # allowed rejections first and all labels after m rejected.
    d = (k-1)//(8*a)
    total = comb(n,k)
    left = sum(min(i,s)*comb(d,i)*comb(n-d,k-i) for i in range(d+1))
    right = sum((s-i)*comb(m,i)*comb(n-m,k-i) for i in range(s))
    assert a*(left+right) <= s*total


if __name__ == '__main__':
    tests = 0
    for mask in range(16):
        cols = [1,2,mask & 3,mask >> 2,3]
        table = {a: len(greedy(cols, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            tests += check(table.__getitem__,order)
    rng = Random(733)
    for _ in range(100):
        tests += check(vamos,rng.sample(range(8),8))
    for a in (2, 5, 20):
        for s in (1, 3, 7):
            sample(80*a*a*s,s,a)
    print(tests, 'interval solves, 9 exact sample error calculations')
