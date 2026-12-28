"""Conditional winners via overlapping packets, checked against every extension."""
from itertools import permutations
from random import Random

from check_loser_cover import ranks


def inputs(rng, n):
    """Natural label order is a topological order. Store the transitive closure."""
    labels = tuple(1 << i for i in range(n))
    pred = {}
    prob = rng.choice((0, .1, .2, .35, .6))
    for i, x in enumerate(labels):
        pred[x] = 0
        for y in labels[:i]:
            if rng.random() < prob:
                pred[x] |= y | pred[y]
    k = rng.randrange(1, n)
    cols = [rng.randrange(1 << k) for _ in labels]
    inside = sum(rng.sample(labels, rng.randrange(1, n)))
    return labels, pred, ranks(cols), inside


def possible(labels, pred, r, inside):
    """Collect the sets of U winners separately for every possible U order."""
    answers = {}

    def visit(seen, order, winners):
        if seen == sum(labels):
            answers.setdefault(order, set()).add(winners)
            return 1
        total = 0
        for x in labels:
            if seen & x or pred[x] & ~seen:
                continue
            more = order + (x,) if x & inside else order
            gain = x & inside if r[seen | x] > r[seen] else 0
            total += visit(seen | x, more, winners | gain)
        return total

    return answers, visit(0, (), 0)


def packets(labels, pred, r, inside):
    """Run all orders, even incompatible ones for the count-decoding check."""
    keys = [x for x in labels if x & inside]
    exterior = {x: pred[x] & ~inside for x in keys}
    copies = {x: [y for y in labels if exterior[x] & y] + [x] for x in keys}
    decoded = {}
    results = {}
    for order in permutations(keys):
        gains = {}
        covered = selected = winners = 0
        for x in order:
            more = covered | x | exterior[x]
            gains[x] = r[more] - r[covered]
            covered = more
            # Repeated occurrences are parallel. Test each occurrence against
            # the selected originals, separately from the prefix calculation.
            for y in copies[x]:
                if r[selected | y] > r[selected]:
                    selected |= y
                    if y == x:
                        winners |= x
            assert r[selected] == r[covered]
        vector = tuple(gains[x] for x in keys)
        assert decoded.setdefault(vector, winners) == winners
        results[order] = winners
    return results, len(results) - len(decoded)


def check(labels, pred, r, inside):
    ground = sum(labels)
    dual = [s.bit_count() + r[ground ^ s] - r[ground] for s in range(ground + 1)]
    reverse = {x: sum(y for y in labels if pred[y] & x) for x in labels}
    ans, extensions = possible(labels, pred, r, inside)
    top, first = packets(labels, pred, r, inside)
    bottom, second = packets(labels[::-1], reverse, dual, inside)
    varying = 0
    for order, choices in ans.items():
        hi = top[order]
        lo = inside ^ bottom[order[::-1]]
        assert hi in choices and lo in choices
        assert all(lo & g == lo and hi | g == hi for g in choices)
        varying += lo != hi
    return extensions, len(ans), varying, first + second


if __name__ == '__main__':
    rng = Random(42800)
    runs = [check(*inputs(rng, n)) for n in (5, 6, 7, 8) for _ in range(150)]
    ext, orders, varying, collisions = map(sum, zip(*runs))
    print(len(runs), 'binary cases,', ext, 'extensions,', orders, 'compatible U orders,',
          varying, 'with varying U winners,', collisions, 'repeated count vectors')
