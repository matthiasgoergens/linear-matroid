"""Comparison-only lexicographic optimisation on a tree of set families."""
from dataclasses import dataclass
from itertools import permutations
from random import Random


@dataclass
class Leaf:
    x: int
    # state i specifies whether the singleton is taken
    states: tuple = (False, True)


@dataclass
class Join:
    left: object
    right: object
    # each state gives a nonempty tuple of allowed child state pairs
    states: tuple


def merge(xs, ys, less):
    i = j = 0
    out = []
    while i < len(xs) and j < len(ys):
        if less(xs[i], ys[j]):
            out.append(xs[i])
            i += 1
        else:
            out.append(ys[j])
            j += 1
    return out + xs[i:] + ys[j:]


def solve(node, less):
    """Return state answers as bit masks, ordered split labels and budget."""
    if isinstance(node, Leaf):
        answers = [int(take) << node.x for take in node.states]
        return answers, [node.x] if len(set(answers)) > 1 else [], 0
    a, x, ac = solve(node.left, less)
    b, y, bc = solve(node.right, less)
    pivots = merge(x, y, less)

    def key(bits):
        return tuple((bits >> i) & 1 for i in pivots)

    answers = [max((a[i] | b[j] for i, j in choices), key=key)
               for choices in node.states]
    # Every strict refinement of the prefix partition marks one split.
    groups = {0}
    mask = 0
    kept = []
    for i in pivots:
        mask |= 1 << i
        refined = {answer & mask for answer in answers}
        if len(refined) > len(groups):
            kept.append(i)
        groups = refined
    assert len(groups) == len(set(answers))
    assert len(kept) < len(groups)
    return answers, kept, ac + bc + len(x) + len(y)


def expand(node):
    if isinstance(node, Leaf):
        return [{int(take) << node.x} for take in node.states]
    a, b = expand(node.left), expand(node.right)
    return [{u | v for i, j in choices for u in a[i] for v in b[j]}
            for choices in node.states]


def run(tree, order, check=True):
    comparisons = 0
    pos = {x: i for i, x in enumerate(order)}

    def less(x, y):
        nonlocal comparisons
        comparisons += 1
        return pos[x] < pos[y]

    answers, labels, budget = solve(tree, less)
    assert comparisons <= budget
    if check:
        def key(bits):
            return tuple((bits >> x) & 1 for x in order)
        assert answers == [max(s, key=key) for s in expand(tree)]
        split = {next(x for x in order if ((a ^ b) >> x) & 1)
                 for a in answers for b in answers if a != b}
        assert labels == sorted(split, key=pos.get)
    return answers, comparisons, budget


def random_tree(rng, start, size):
    if size == 1:
        return Leaf(start)
    k = rng.randrange(1, size)
    a = random_tree(rng, start, k)
    b = random_tree(rng, start+k, size-k)
    pairs = [(i, j) for i in range(len(a.states)) for j in range(len(b.states))]
    return Join(a, b, tuple(tuple(rng.sample(pairs, rng.randint(1, len(pairs))))
                            for _ in range(rng.randint(1, 5))))


def parity(start, pairs):
    # Choose one label per pair, tracking parity of the number of right picks.
    if pairs == 1:
        return Join(Leaf(start), Leaf(start+1), (((1, 0),), ((0, 1),)))
    k = pairs // 2
    return Join(parity(start, k), parity(start+2*k, pairs-k),
                (((0, 0), (1, 1)), ((1, 0), (0, 1))))


if __name__ == '__main__':
    rng = Random(438)
    tree = parity(0, 4)
    for order in permutations(range(8)):
        run(tree, order)
    for _ in range(1000):
        n = rng.randint(2, 10)
        run(random_tree(rng, 0, n), rng.sample(range(n), n))
    print('40320 parity orders and 1000 random families passed')
    m = 4096
    order = rng.sample(range(2*m), 2*m)
    answers, used, budget = run(parity(0, m), order, check=False)
    assert used <= budget < 4*m
    # Check the accepting answer when the cheapest choices already have even parity.
    pos = {x: i for i, x in enumerate(order)}
    chosen = [min((i, i+1), key=pos.get) for i in range(0, 2*m, 2)]
    winner = sum(1 << i for i in chosen)
    assert answers[sum(chosen) % 2] == winner
    print(f'{2*m} labels, {used} comparisons, budget {budget}')
