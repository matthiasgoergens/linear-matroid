"""Exhaustive small-order check. Sorting stands in for median selection."""
from functools import cache
from itertools import permutations
from random import Random


def rank_table(cols):
    @cache
    def rank(S):
        pivots = {}
        for x in S:
            v = cols[x]
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                pivots[v.bit_length()] = v
        return len(pivots)
    return rank


def evaluate(order, rank):
    S = frozenset()
    out = {}
    for x in order:
        out[x] = rank(S | {x}) - rank(S)
        S = S | {x}
    return out


def check(n, seed):
    rng = Random(seed)
    labels = tuple(range(n))
    def random_rank():
        return rank_table([rng.randrange(1, 16) for _ in labels])
    M = random_rank()
    if seed % 2:
        N = random_rank()
    else:
        A = frozenset(labels[:n//2])
        def N(S):
            return M(S & A) + M(S | A) - M(A)
    P = [(x, y) for x in labels for y in labels if x < y and rng.random() < .12]
    orders = [o for o in permutations(labels) if all(o.index(x) < o.index(y) for x, y in P)]
    def gap(S):
        return M(S) - N(S)
    answers = {o: evaluate(o, gap) for o in orders}
    cap = max_changes(answers)
    adj = {x: set() for x in labels}
    for o in orders:
        best = [0, 0]
        for i, (x, y) in enumerate(zip(o, o[1:])):
            p = o[:i] + (y, x) + o[i+2:]
            hit = p in answers and answers[p] != answers[o]
            if hit:
                adj[x].add(y)
                adj[y].add(x)
            best.append(max(best[-1], best[-2] + hit))
        assert best[-1] <= cap
    rest = set(labels)
    while rest:
        C = {rest.pop()}
        while not C.issuperset(set().union(*(adj[x] for x in C))):
            C |= set().union(*(adj[x] for x in C))
        rest -= C
        def project(o):
            return tuple(x for x in o if x in C)
        local = {}
        for o in orders:
            ans = {x: answers[o][x] for x in C}
            assert local.setdefault(project(o), ans) == ans
        @cache
        def scan(S, U):
            candidates = [o for o in local if frozenset(o[:len(S)]) == S
                          and frozenset(o[:len(S)+len(U)]) == S | U]
            outputs = {tuple(local[o][x] for x in sorted(U)) for o in candidates}
            if len(outputs) == 1:
                return {o: (dict(zip(sorted(U), next(iter(outputs)))), 0) for o in candidates}
            result = {}
            for o in candidates:
                L = frozenset(o[len(S):len(S)+len(U)//2])
                a, t = scan(S, L)[o]
                b, u = scan(S | L, U - L)[o]
                result[o] = (a | b, len(U) + t + u)
            return result
        s = max_changes(local)
        for o, (ans, cost) in scan(frozenset(), frozenset(C)).items():
            assert ans == local[o]
            assert cost <= len(C) * (s.bit_length() + 4)
    return len(orders)


def max_changes(table):
    return max(sum(v != 0 for v in ans.values()) for ans in table.values())


if __name__ == '__main__':
    print(sum(check(6, seed) for seed in range(80)), 'compatible orders')
