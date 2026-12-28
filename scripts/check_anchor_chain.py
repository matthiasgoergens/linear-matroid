"""Check the anchor compiler. Sorted scans simulate the comparison solvers."""
from itertools import permutations
from random import Random

from check_batch_repair import vamos, scan
from check_boundary import greedy
from check_cyclic_split import subsets


def check(order, rank, anchors):
    ground = frozenset(order)
    # Factor outputs are unordered sets.
    rules = []
    for j, u in zip(anchors, anchors[1:]):
        block = u-j
        winners = scan(rank, j, [x for x in order if x in block])
        rules.append((u-winners, rank(j)))
    rules.append((ground, rank(ground)))
    answer = set()
    prefix = set()
    for x in order:
        prefix.add(x)
        if all(x not in f or len(answer & f) < q for f, q in rules):
            answer.add(x)
        cost = min(rank(j | (prefix & u)) + len(prefix-u)
                   for j, u in zip(anchors, anchors[1:]))
        assert len(answer) == cost == rank(prefix)
    assert answer == scan(rank, set(), order)


def universal(order, rank):
    e = frozenset(order)
    cyclic = [f for f in subsets(e)
              if all(rank(f | {x}) > rank(f) for x in e-f)
              and all(rank(f-{x}) == rank(f) for x in f)]
    anchors = [f for f in cyclic if f and f != e and
               all(f <= g or g <= f for g in cyclic)]
    return [frozenset(), *anchors, e]


def run():
    rng = Random(103)
    for order in permutations(range(8)):
        check(order, vamos, universal_vamos)
    print('Vamos orders', 40320)
    for _ in range(500):
        n = rng.randrange(1, 10)
        cols = [rng.randrange(1 << rng.randrange(5)) for _ in range(n)]
        rank = lambda s: len(greedy(cols, (), s))
        order = rng.sample(range(n), n)
        check(order, rank, universal(order, rank))
        # A random chain of closures of actual cheap prefixes.
        chain = {frozenset(), frozenset(order)}
        for k in range(n):
            if rng.randrange(2):
                p = set(order[:k])
                chain.add(frozenset(x for x in order if rank(p | {x}) == rank(p)))
        check(order, rank, sorted(chain, key=len))
    print('binary orders, two chains each', 500)

    for _ in range(1000):
        # Free products of rank-2 partition matroids and Vamos. For the rank-2 factor each
        # private pair is a parallel class.
        factors = [rng.choice([4, 8]) for _ in range(rng.randrange(2, 9))]
        anchors = [frozenset(range(sum(factors[:i]))) for i in range(len(factors)+1)]
        order = rng.sample(range(sum(factors)), sum(factors))
        def rank(s):
            value = before = 0
            for j, u, n in zip(anchors, anchors[1:], factors):
                local = {x-len(j) for x in s & (u-j)}
                r = vamos(local) if n == 8 else len({x//2 for x in local})
                value = min(value + len(local), before + r)
                before += n//2
            return value
        check(order, rank, anchors)
        surviving = set(anchors)
        for j, u, n in zip(anchors, anchors[1:], factors):
            central = set([x for x in order if x in u-j][:n//2])
            for f in subsets(u-j):
                if len(f & central) > rank(j | f)-rank(j):
                    surviving.add(j | f)
        chain = sorted(surviving, key=len)
        assert all(j < u for j, u in zip(chain, chain[1:]))
        check(order, rank, chain)
    print('mixed products, two chains each', 1000)


if __name__ == '__main__':
    universal_vamos = universal(range(8), vamos)
    run()
