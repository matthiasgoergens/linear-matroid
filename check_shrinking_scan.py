"""Exhaustive tiny order checks for history-dependent shrinking choice rows."""
from collections import Counter
from itertools import combinations, permutations
from random import Random


def random_row(rng, labels):
    """A fixed table on all reachable histories, sampled before seeing any order."""
    table = {}

    def grow(history, live):
        table[history] = live
        for head in sorted(live):
            keep = rng.choice([0, .35, .8, 1])
            tail = frozenset(x for x in sorted(live - {head}) if rng.random() < keep)
            grow(history + (head,), tail)

    grow((), frozenset(x for x in labels if rng.random() < .65))
    return table


def direct(rows, order):
    arcs = set()
    result = []
    for row in rows:
        history = ()
        while live := row[history]:
            head = min(live, key=order.index)
            arcs.update((head, x) for x in live - {head})
            history += (head,)
        result.append(history)
    return result, arcs


def components(block, edges):
    adjacent = {x: set() for x in block}
    for x, y in edges:
        if x in adjacent and y in adjacent:
            adjacent[x].add(y)
            adjacent[y].add(x)
    unseen = set(block)
    parts = []
    while unseen:
        stack = [min(unseen)]
        part = set()
        while stack:
            x = stack.pop()
            if x in unseen:
                unseen.remove(x)
                part.add(x)
                stack.extend(adjacent[x])
        parts.append(part)
    return parts


def trial(rows, order, stats):
    expected, arcs = direct(rows, order)
    history = [()] * len(rows)

    def visit(block):
        # The recursive client sees only current availability and the block.
        live = [row[h].intersection(block) for row, h in zip(rows, history)]
        parts = components(block, (e for keys in live for e in combinations(keys, 2)))
        assert parts == components(block, arcs), (block, order, parts, arcs)
        stats['blocks'] += 1
        stats['disconnected blocks'] += len(parts) > 1
        for part in parts:
            if len(part) == 1:
                x, = part
                for i, row in enumerate(rows):
                    h = history[i]
                    if x in row[h]:
                        history[i] += (x,)
                        assert row[history[i]] <= row[h] - {x}
                        stats['early stops'] += len(row[h]) > 1 and not row[history[i]]
                continue
            # Use the hidden order solely to implement an earlier/later split.
            keys = tuple(x for x in block if x in part)
            mid = len(keys) // 2
            visit(keys[:mid])
            visit(keys[mid:])

    visit(order)
    assert history == expected, (order, history, expected)
    stats['orders'] += 1


if __name__ == '__main__':
    rng = Random(2702)
    counts = Counter()
    # Equal selected sets can leave different states. The two prefix orders
    # below force different decisions in the second half of the root split.
    row = {(): {0, 1, 2, 3}, (0,): {1, 2, 3}, (1,): {0, 2, 3},
           (2,): set(), (3,): set(), (0, 1): {2}, (1, 0): {3},
           (0, 1, 2): set(), (1, 0, 3): set()}
    for a in (0, 1):
        for b in (2, 3):
            row[a, b] = set()
    for perm in permutations(range(4)):
        trial([row], perm, counts)
    for n in range(1, 7):
        for _ in range(30):
            system = [random_row(rng, range(n)) for _ in range(rng.randrange(1, 8))]
            for perm in permutations(range(n)):
                trial(system, perm, counts)
    print(dict(counts))
