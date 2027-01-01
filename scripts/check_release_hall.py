"""Enumerate all releases and matching costs for sampled graphs and partitions."""
from itertools import permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(order, B, rank, rng):
    E = frozenset(order)
    answers = {S: (B-S) | scan(rank, B-S, [x for x in order if x in S])
               for S in subsets(E)}
    lifts = set(map(frozenset, answers.values()))
    matchings = [[tuple(zip(B-Q, p)) for p in permutations(Q-B)] for Q in lifts]

    def test(edges):
        worst = max(min(sum(e not in edges for e in pairs) for pairs in choices)
                    for choices in matchings)
        empty = max(len(Q-B) for S, Q in answers.items()
                    if all(a not in S or b not in S for a, b in edges))
        assert worst == empty
        return worst

    test({(a, b) for a in B for b in E-B if rng.randrange(2)})
    block = [rng.randrange(5) for _ in E]
    d = test({(a, b) for a in B for b in E-B if block[a] == block[b]})
    cuts = [frozenset(x for x in E if block[x] in I) for I in subsets(set(block))]
    losses = [max(len(B & U)-len(Q & U) for Q in lifts) for U in cuts]
    assert max(losses) == d
    assert d * len(cuts) <= 4 * sum(losses)
    return d > 0 and d * len(cuts) == 4 * sum(losses)


if __name__ == '__main__':
    rng = Random(8125)
    tight = 0
    for i in range(400):
        if i < 200:
            cols = [1, 2, 4, 8] + [rng.randrange(16) for _ in range(4)]
            table = {a: len(greedy(cols, (), a)) for a in subsets(range(8))}
            rank = table.__getitem__
        else:
            rank = vamos
        B = frozenset(scan(rank, frozenset(), rng.sample(range(8), 8)))
        tight += check(rng.sample(range(8), 8), B, rank, rng)
    assert tight
    print(f'200 binary and 200 Vamos cases, all releases, factor four tight in {tight}')
