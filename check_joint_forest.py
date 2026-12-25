"""Joint split transcript for several matroids on one hidden label order."""
from bisect import bisect_right
from collections import Counter
from itertools import combinations, product
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_contact_forest import forest
from check_hidden_packets import exchanges
from check_split_code import decode, parts


def imbalance(n, edges):
    delta = [0]*n
    for a, b in edges:
        delta[a] -= 1
        delta[b] += 1
    return tuple(delta)


def recover_bases(ids, ranks, counts, stats):
    """Exhaust all tuples of bases, using no comparisons."""
    choices = []
    for rank in ranks:
        r = rank(ids)
        choices.append([s for s in map(frozenset, combinations(ids, r)) if rank(s) == r])
    solutions = []
    for candidate in product(*choices):
        stats['basis tuples'] += 1
        if Counter(x for basis in candidate for x in basis) == counts:
            solutions.append(candidate)
    assert len(solutions) == 1
    return solutions[0]


def recover_forest(n, edges, delta, stats):
    """Lexicographic search among unweighted spanning forests."""
    size = len(forest(n, edges))
    for candidate in combinations(edges, size):
        stats['edge subsets'] += 1
        if imbalance(n, candidate) == delta and len(forest(n, candidate)) == size:
            return candidate
    raise AssertionError('no forest matches signed degrees')


def trial(ranks, order, anchors, height, limit, stats):
    n = len(order)
    ids = frozenset(order)
    pos = {x: i for i, x in enumerate(order)}
    anchor_ranks = sorted(pos[x] for x in anchors)
    cell = [bisect_right(anchor_ranks, pos[x]) for x in range(n)]
    assert max(cell) < 1 << height
    q = [pos[x]+n*int(format(cell[x], 'b'), 4) for x in range(n)]

    bases = tuple(frozenset(scan(rank, set(), order)) for rank in ranks)
    counts = Counter(x for basis in bases for x in basis)
    if n <= 6:
        assert recover_bases(ids, ranks, counts, stats) == bases
    edges = tuple(sorted({edge for rank, basis in zip(ranks, bases)
                          for edge in exchanges(rank, ids, basis)}))
    stats['mixed roles'] += len({x for x, _ in edges} & {y for _, y in edges})
    gap = {(x, y): q[y]-q[x] for x, y in edges}
    assert all(g > 0 for g in gap.values())
    tree = forest(n, sorted(edges, key=lambda e: (gap[e], e)))
    delta = imbalance(n, tree)
    assert sum(gap[e] for e in tree) == sum(a*b for a, b in zip(delta, q))
    if n <= 6:
        assert recover_forest(n, edges, delta, stats) == tree
        stats['exhaustive decodes'] += 1
    splits = {(x, y): height-(cell[x] ^ cell[y]).bit_length() for x, y in tree}
    for m in range(height+1):
        kept = [e for e in tree if splits[e] >= m]
        internal = [(x, y) for x, y in edges
                    if cell[x] >> (height-m) == cell[y] >> (height-m)]
        assert parts(ids, kept) == parts(ids, internal)
        stats['levels'] += 1

    # Client never sees the optimum or its exchange graph. It constructs
    # the union of the fundamental graphs using bases from public ID order.
    calls, roots = [], []
    answers = [set() for _ in ranks]

    def visit(active, contracted, m):
        structural = set()
        for rank in ranks:
            def minor(s, r=rank, base=rank(contracted)):
                return r(contracted | s) - base

            basis = frozenset(scan(minor, set(), sorted(active)))
            structural.update(exchanges(minor, active, basis))
        for comp in sorted(parts(active, structural), key=min):
            if m == height or len(comp) <= limit:
                calls.append((m, comp, None))
                seq = sorted(comp, key=pos.get)
                for rank, answer in zip(ranks, answers):
                    answer.update(scan(rank, contracted, seq))
                continue
            left = frozenset(x for x in comp if not (cell[x] >> (height-1-m)) & 1)
            roots.append(int(min(comp) not in left))
            calls.append((m, comp, left))
            stats['bit requests'] += len(comp)
            visit(left, contracted, m+1)
            visit(comp-left, contracted | left, m+1)

    visit(ids, frozenset(), 0)
    assert tuple(answers) == bases
    assert decode(n, height, limit, splits, roots) == calls
    stats['root bits'] += len(roots)
    stats['matroids'] += len(ranks)
    stats['trials'] += 1


def family(n, rng):
    cols = rng.choices(range(1 << (n//2)), k=n)
    yield lambda s: len(greedy(cols, (), s))
    if n == 8:
        yield vamos
    for j in range(2 if n <= 6 else rng.randrange(2, 10)):
        support = frozenset(rng.sample(range(n), rng.randrange(2, n+1)))
        cap = 1 if not j else rng.randrange(1, len(support))
        yield lambda s, a=support, c=cap: min(c, len(a & s))


if __name__ == '__main__':
    rng = Random(99171)
    stats = Counter()
    for n, repetitions in [(5, 250), (6, 300), (8, 200), (24, 200), (48, 30)]:
        for _ in range(repetitions):
            order = rng.sample(range(n), n)
            height = rng.randrange(1, 9)
            anchors = rng.choices(order, k=rng.randrange(1 << height))
            trial(tuple(family(n, rng)), order, anchors, height,
                  rng.choice([1, 2, height]), stats)
    assert stats['mixed roles'] and 0 < stats['root bits'] < stats['bit requests']
    print(dict(stats))
