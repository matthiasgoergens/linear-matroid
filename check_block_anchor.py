"""Check the outside decoder for binary columns, including loops and parallels."""
from itertools import combinations, permutations


def scan(cols, order, fixed=()):
    span = {0}
    picks = set()
    for x in (*fixed, *order):
        if cols[x] not in span:
            span |= {a ^ cols[x] for a in span}
            picks.add(x)
    return picks.difference(fixed)


def run():
    labels = tuple(range(6))
    block = {0, 1}
    outside = set(labels) - block
    checks = changed = 0
    for cols in ((1, 2, 4, 3, 5, 6), (1, 2, 3, 1, 2, 3),
                 (0, 1, 1, 2, 2, 4), (1, 1, 1, 1, 1, 1)):
        for order in permutations(labels):
            full = scan(cols, order)
            rest = [x for x in order if x in outside]
            live = scan(cols, rest) - scan(cols, rest, block)
            assert len(live) <= len(block)
            for i in block:
                earlier = block.intersection(order[:order.index(i)])
                for hidden_tuple in combinations(outside, 2):
                    hidden = set(hidden_tuple)
                    if hidden & live:
                        continue
                    shown = [x for x in rest if x not in hidden]
                    answers = []
                    for add in (set(), {i}):
                        fixed = earlier | add
                        answer = scan(cols, rest, fixed)
                        decoded = scan(cols, shown, fixed | (hidden & full))
                        assert answer == decoded | (hidden & full)
                        answers.append(decoded)
                    pivot = answers[0] - answers[1]
                    # Check every possible insertion slot against the
                    # two outside solves, without using an exchange oracle.
                    bits = [i in scan(cols, rest[:j]+[i], earlier)
                            for j in range(len(rest)+1)]
                    assert pivot == {x for x, a, b in zip(rest, bits, bits[1:])
                                     if a and not b}
                    changed += bool(pivot)
                    checks += 1
    print(checks, 'outside decodings,', changed, 'with a threshold')


if __name__ == '__main__':
    run()
