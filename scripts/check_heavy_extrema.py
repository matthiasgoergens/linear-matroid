"""Exhaustive threshold-greedy first-span check on 3-by-3 graphs.

Explore all minimum-lower ties and legal probe slots. This checks correctness
and expiration of unboosted forecasts, independently of the voting strategy.
Run with python3 scripts/check_heavy_extrema.py.
"""
from collections import Counter
from itertools import permutations, product

KEYS = QUERIES = range(3)


def scan(graph, k, order):
    winners = []
    covered = set()
    extras = []
    for x in order:
        fresh = graph[x] - covered
        if len(fresh) >= k:
            winners.append(x)
            covered.update(fresh)
        else:
            extras.extend((q, x) for q in fresh)
    return tuple(winners), covered, extras


def audit_code(graph, winners, covered, k):
    queries = sorted(covered)
    options = [tuple(x for x in winners if q in graph[x]) for q in queries]
    owner = tuple(xs[0] for xs in options)
    counts = Counter(owner)
    assert all(counts[x] >= k for x in winners)
    assert [p for p in product(*options) if Counter(p) == counts] == [owner]

    # Transitive closure of the inequalities forced by the assignment.
    edges = {(xs[0], y) for xs in options for y in xs[1:]}
    for v in winners:
        edges |= {(x, y) for x in winners for y in winners
                  if (x, v) in edges and (v, y) in edges}
    for mask in range(1 << len(winners)):
        anti = {x for i, x in enumerate(winners) if mask >> i & 1}
        if any(x in anti and y in anti for x, y in edges):
            continue
        for x in anti:
            private = {q for q, w in zip(queries, owner) if x == w}
            assert len(private) >= k
            assert all(private.isdisjoint(graph[y]) for y in anti - {x})


def check(graph, k, order, stats):
    pos = {x: i for i, x in enumerate(order, 1)}
    winners, covered, _ = scan(graph, k, order)
    audit_code(graph, winners, covered, k)
    prefixes = [scan(graph, k, order[:i])[:2] for i in range(len(order) + 1)]
    t = [next(i for i, (_, s) in enumerate(prefixes) if len(graph[x] - s) < k)
         for x in KEYS]
    answers = [next((x for x in order if q in graph[x]), None) for q in QUERIES]

    def visit(chain, pending, extras, expires):
        if not pending:
            assert not expires
            chosen, seen, tail = scan(graph, k, chain)
            assert chosen == winners and seen == covered
            candidates = [list() for _ in QUERIES]
            for q, x in extras + tail:
                candidates[q].append(x)
            assert len(extras + tail) <= (k - 1) * (len(order) - len(winners))
            for q in seen:
                candidates[q].append(next(x for x in chosen if q in graph[x]))
            assert [min(xs, key=pos.get, default=None) for xs in candidates] == answers
            stats['leaves'] += 1
            return

        ix = {y: i for i, y in enumerate(chain)}
        lo = min(ix.get(a, -1) + 1 for a, _ in pending.values())
        a = pos[chain[lo - 1]] if lo else 0
        chosen, seen, _ = scan(graph, k, chain[:lo])
        assert (chosen, seen) == prefixes[a]
        for x, (lower, upper) in pending.items():
            if ix.get(lower, -1) + 1 != lo:
                continue
            rest = pending.copy()
            del rest[x]
            fresh = graph[x] - seen
            assert (len(fresh) < k) == (t[x] <= a)
            if len(fresh) < k:
                assert x not in winners
                stats['discard'] += 1
                stats['expired'] += int(x in expires)
                visit(chain, rest, extras + [(q, x) for q in fresh], expires - {x})
                continue
            assert x not in expires
            assert a < t[x] <= pos[x] < pos.get(upper, len(order) + 1)
            forecast = sum(pos[y] < t[x] for y in chain)
            hi = ix.get(upper, len(chain))
            assert lo <= forecast <= hi
            for z in range(lo, hi + 1):
                if z and pos[x] < pos[chain[z - 1]]:
                    assert forecast < z
                    visit(chain, {**rest, x: (lower, chain[z - 1])}, extras, expires)
                elif z < len(chain) and pos[x] > pos[chain[z]]:
                    due = expires | {x} if forecast <= z else expires
                    visit(chain, {**rest, x: (chain[z], upper)}, extras, due)
                else:
                    visit(chain[:z] + (x,) + chain[z:], rest, extras, expires)

    visit((), dict.fromkeys(KEYS, (None, None)), [], set())
    stats['cases'] += 1


if __name__ == '__main__':
    stats = Counter()
    for masks in product(range(8), repeat=3):
        graph = tuple({q for q in QUERIES if mask >> q & 1} for mask in masks)
        for order in permutations(KEYS):
            for k in (1, 2, 3):
                check(graph, k, order, stats)
    print(dict(stats))
