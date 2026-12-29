"""Compare sensitive adjacent swaps, triangular sequences and greedy pivots."""
from collections import defaultdict, Counter
from functools import cache
from itertools import permutations, combinations
from random import Random

from check_packet_splice import greedy


def swaps(order, answers):
    # Earliest finishing first maximises the number of disjoint adjacent pairs.
    count = i = 0
    while i+1 < len(order):
        other = order[:i] + (order[i+1], order[i]) + order[i+2:]
        if other in answers and answers[other] != answers[order]:
            count += 1
            i += 2
        else:
            i += 1
    return count


def triangular(arcs, Z):
    @cache
    def longest(rest):
        return max((1 + longest(frozenset((y, w) for y, w in rest if (y, z) not in Z))
                    for x, z in rest), default=0)

    return longest(frozenset(arcs))


def pivots(order, arcs, Z):
    # Even timestamps for labels and odd timestamps for preceding gaps.
    pos = {x: 2*i for i, x in enumerate(order)}
    left = {}
    rounds = 0
    while remaining := {z for x, z in arcs if x not in left}:
        pivot = min(remaining, key=pos.get)
        for x, _ in arcs:
            if x not in left and (x, pivot) in Z:
                left[x] = pos[pivot]-1
        rounds += 1
    right = {z: max(left[x] for x, w in arcs if w == z) for z in {w for _, w in arcs}}
    for x, z in arcs:
        assert pos[x] < left[x] <= right[z] < pos[z]
    return rounds


def subsets(items):
    for k in range(len(items)+1):
        yield from combinations(items, k)


def frontier(cols, P):
    # Reduce available vectors modulo the ideal, then count independent
    # nonzero residues that each occur at least twice.
    best = 0
    E = set(range(len(cols)))
    for prefix in subsets(E):
        if any(y in prefix and x not in prefix for x, y in P):
            continue
        span = {0}
        for i in prefix:
            span |= {v ^ cols[i] for v in span}
        live = {i for i in E-set(prefix)
                if all(x in prefix for x, y in P if y == i)}
        counts = Counter(min(v ^ cols[i] for v in span) for i in live)
        for v, times in counts.items():
            if times >= 2:
                span |= {w ^ v for w in span}
        best = max(best, len(span).bit_length()-1-len(greedy(cols, prefix)))
    return best


def private(arcs, Z):
    return max(sum(any((x, z) in arcs and all(t == z or (x, t) not in Z for t in C)
                       for x, _ in arcs) for z in C)
               for C in subsets({z for _, z in arcs}))


def trial(rng, n):
    E = set(range(n))
    dim = rng.randint(1, n)
    cols = [rng.randrange(1 << dim) for _ in range(n)]
    P = set()
    density = rng.uniform(0, .6)
    for z in range(n):
        parents = {y for y in range(z) if rng.random() < density}
        P |= {(x, z) for x, y in P if y in parents} | {(y, z) for y in parents}
    answers = {}
    groups = defaultdict(list)
    for order in permutations(range(n)):
        if all(order.index(x) < order.index(z) for x, z in P):
            B = frozenset(greedy(cols, order))
            answers[order] = B
            groups[B].append(order)
    stats = Counter(instances=1, extensions=len(answers), bases=len(groups))
    width = 0
    for B, orders in groups.items():
        exchange = {(x, z) for x in B for z in E-B
                    if len(greedy(cols, (B-{x}) | {z})) == len(B)}
        Z = P | exchange
        for y in range(n):
            Z |= {(x, z) for x, a in Z if a == y for b, z in Z if b == y}
        arcs = exchange-P
        width = max(width, private(arcs, Z))
        s = max(swaps(o, answers) for o in orders)
        t = triangular(arcs, Z)
        g = max(pivots(o, arcs, Z) for o in orders)
        assert s == t == g, (cols, P, B, s, t, g)
        stats['nontrivial'] += s >= 2
        stats['three_plus'] += s >= 3
    assert width == frontier(cols, P), (cols, P, width)
    return stats


if __name__ == '__main__':
    rng = Random(20261230)
    total = Counter()
    for size in range(1, 9):
        for _ in range(40):
            total.update(trial(rng, size))
    print(dict(total))
