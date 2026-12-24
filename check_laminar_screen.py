"""Check rank quotas, local repairs and rejection groups on binary matroids."""
from itertools import combinations
from random import Random

from check_boundary import greedy


def hierarchy(rng, labels):
    """Split into disjoint siblings, allowing some labels to remain at the parent."""
    yield frozenset(labels)
    if len(labels) > 1 and rng.randrange(5):
        k = rng.randint(2, min(len(labels), 5))
        for i in range(k):
            if rng.randrange(4):
                yield from hierarchy(rng, labels[i::k])


def check(columns, order, nodes, exhaustive=True):
    def rank(labels):
        return len(greedy(columns, (), labels))

    assert frozenset(order) in nodes
    caps = {a: rank(a) for a in nodes}
    h = set()
    for x in order:
        if all(len(h & a) < caps[a] for a in nodes if x in a):
            h.add(x)
    true = greedy(columns, (), order)
    assert len(h) == len(true)
    tight = {a: set() for a in nodes if len(h & a) == caps[a]}
    for x in set(order) - h:
        a = min((a for a in tight if x in a), key=len)
        tight[a].add(x)

    extensions = 0
    for a, group in tight.items():
        local_order = [x for x in order if x in a]
        local = greedy(columns, (), local_order)
        assert not (true & (a - local))
        ha = h & a
        rh = rank(ha)
        if group:
            assert all(order.index(y) < order.index(x) for y in ha for x in group)
            assert len(true & group) <= rank(ha | group) - rh

        prefixes = [set(local_order[:i]) for i in range(len(a)+1)]
        for p in prefixes:
            assert len(p & ha) >= rank(p)
        if exhaustive:
            # Exactly the bases extending some maximal independent subset of ha.
            for subset in combinations(a, caps[a]):
                b = set(subset)
                if len(b & ha) == rh and rank(b) == caps[a]:
                    extensions += 1
                    assert all(len(p & local) - len(p & b) <= len(ha) - rh
                               for p in prefixes)
    return h, true, len(tight), extensions


def chain(r):
    columns = []
    for i in range(r):
        columns.extend([1 << max(0, i-1), 1 << i])
    nodes = [frozenset(range(2*i)) for i in range(1, r+1)]
    h, true, _, _ = check(columns, list(range(2*r)), nodes, exhaustive=r <= 6)
    assert h == set(range(0, 2*r, 2))
    assert len(h) - len(greedy(columns, (), h)) == 1
    assert len(h - true) == r - 1


if __name__ == '__main__':
    rng = Random(701)
    total = bases = 0
    for _ in range(3000):
        n = rng.randint(1, 11)
        size = 1 << rng.randint(0, n)
        cols = [rng.randrange(size) for _ in range(n)]
        family = list(hierarchy(rng, rng.sample(range(n), n)))
        _, _, tight_nodes, extensions = check(cols, rng.sample(range(n), n), family)
        total += tight_nodes
        bases += extensions
    print('3000 random binary cases,', total, 'tight nodes,', bases, 'basis extensions')
    for r in range(2, 33):
        chain(r)
    print('Chain ranks 2..32 have nullity one and r-1 misses')


def worst_cases(cols):
    """Group every order by its relaxed answer and check every target subset."""
    from itertools import permutations
    n = len(cols)
    nodes = [set(range(i)) for i in range(2, n + 1, 2)]
    caps = [len(greedy(cols, (), a)) for a in nodes]
    def relaxed(order):
        h = set()
        for x in order:
            if all(len(h & a) < c for a, c in zip(nodes, caps) if x in a):
                h.add(x)
        return frozenset(h)
    answers = {}
    for order in permutations(range(n)):
        answers.setdefault(relaxed(order), set()).add(frozenset(greedy(cols, (), order)))
    count = 0
    for h, opts in answers.items():
        outside = list(set(range(n)) - h)
        labels = list(range(n))
        for mask in range(1 << n):
            target = {x for i, x in enumerate(labels) if mask & (1 << i)}
            schedule = sorted(h & target)
            jumps = len(greedy(cols, (), schedule))
            for a, c in zip(nodes, caps):
                if len(a & h) == c:
                    schedule.extend(sorted((h & a) - set(schedule)))
                    group = (a & target) - set(schedule)
                    jumps += len(greedy(cols, schedule, sorted(group)))
                    schedule.extend(sorted(group))
            schedule.extend(sorted(set(outside) - target))
            assert relaxed(schedule) == h
            assert jumps == len(target & greedy(cols, (), schedule))
            assert jumps == max(len(target & g) for g in opts)
            count += 1
    return count


if __name__ == '__main__':
    rng = Random(707)
    print(sum(worst_cases([rng.randrange(8) for _ in range(6)]) for _ in range(100)),
          'target sets across 100 six-label chains, all orders')


def projection_test(cols, rng):
    """Maximise before averaging over contractions, fixing only the relaxed set."""
    from itertools import permutations
    n = len(cols)
    nodes = [set(range(i)) for i in range(2, n + 1, 2)]
    caps = [len(greedy(cols, (), a)) for a in nodes]
    basis = sorted(greedy(cols, (), range(n)))
    contractions = [{x for i, x in enumerate(basis) if mask & (1 << i)}
                    for mask in range(1 << len(basis))]
    target = {x for x in range(n) if rng.randrange(2)}
    best = {}
    for order in permutations(range(n)):
        h = set()
        for x in order:
            if all(len(h & a) < c for a, c in zip(nodes, caps) if x in a):
                h.add(x)
        maxima = best.setdefault(frozenset(h), [0] * len(contractions))
        for i, d in enumerate(contractions):
            maxima[i] = max(maxima[i], len(target & greedy(cols, d, order)))
    for h, maxima in best.items():
        schedule = sorted(h & target)
        for a, c in zip(nodes, caps):
            if len(a & h) == c:
                schedule.extend(sorted((h & a) - set(schedule)))
                schedule.extend(sorted((a & target) - set(schedule)))
        schedule.extend(sorted(set(range(n)) - set(schedule)))
        assert [len(target & greedy(cols, d, schedule)) for d in contractions] == maxima


if __name__ == '__main__':
    rng = Random(285)
    for _ in range(50):
        projection_test([rng.randrange(8) for _ in range(6)], rng)
    print('50 chains, simultaneous maxima for every contraction of a basis')
