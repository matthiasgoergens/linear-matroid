"""Combine three laminar greedy answers for all weight orders on Vamos."""
from functools import lru_cache
from itertools import permutations
from chain_pivots import solve
from check_batch_repair import vamos, scan
from check_cyclic_split import subsets
from check_two_rank import solve as greedy_quotas, feasible


e = frozenset(range(8))
# The five exceptional four-sets are pairs of legs. Each matching gives
# disjoint sets, hence one laminar family when the root is included.
matchings = [[(0, 1)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
rules = [[(e, 4)]+[(frozenset(x for x in e if x//2 in pair), 3)
                    for pair in matching] for matching in matchings]


@lru_cache(None)
def prepare(answers):
    pred = {x: set() for x in e}
    for quotas, h in zip(rules, answers):
        for y in e-h:
            pred[y].update(x for x in h if feasible(h-{x} | {y}, quotas))
    for z in e:
        for x in e:
            if z in pred[x]:
                pred[x].update(pred[z])
    color = {x: tuple(x in h for h in answers) for x in e}
    return pred, color


if __name__ == '__main__':
    for s in subsets(e):
        assert vamos(s) == min(len(greedy_quotas(sorted(s), q)) for q in rules)
    peak = total = 0
    for count, order in enumerate(permutations(e), 1):
        # Reference scans provide the three input sets. Count only the
        # comparisons that combine those sets.
        answers = tuple(greedy_quotas(order, q) for q in rules)
        pred, color = prepare(answers)
        pos = {x: i for i, x in enumerate(order)}
        used = []
        def cheaper(x, y):
            used.append(1)
            return pos[x] < pos[y]
        assert solve(pred, color, vamos, cheaper) == scan(vamos, frozenset(), order)
        total += len(used)
        peak = max(peak, len(used))
    print(count, 'orders,', prepare.cache_info().currsize, 'answer triples,',
          peak, 'peak,', total/count, 'mean additional comparisons')
