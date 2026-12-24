"""Exact label-sampling MSF reference, checked against Kruskal."""
from collections import defaultdict, deque
from dataclasses import dataclass
from random import Random


@dataclass(frozen=True)
class Edge:
    ident: int
    u: int
    v: int
    label: int


class Oracle:
    """Comparison model; scans implement each min/max set query."""
    def __init__(self):
        self.comparisons = 0

    def minset(self, values, key=lambda x: x):
        values = list(values)
        if not values:
            return None
        best = values[0]
        for x in values[1:]:
            self.comparisons += 1
            if key(x) < key(best):
                best = x
        return best

    def maxset(self, values):
        values = list(values)
        if not values:
            return None
        best = values[0]
        for x in values[1:]:
            self.comparisons += 1
            if x > best:
                best = x
        return best

    def at_most(self, a, b):
        return self.minset((a, b)) == a


class DSU:
    def __init__(self, items):
        self.p = {x: x for x in items}

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return False
        self.p[b] = a
        return True


class Solver:
    def __init__(self, rng, oracle, stats):
        self.rng, self.oracle, self.stats = rng, oracle, stats

    def solve(self, arcs, vertices):
        arcs = [e for e in arcs if e.u != e.v]
        if not arcs:
            return set()
        self.stats['calls'] += 1
        boruvka = set()
        # Two Boruvka rounds. Arc endpoints are in the current quotient.
        for _ in range(2):
            selected = set()
            for v in vertices:
                outgoing = [e for e in arcs if e.u != e.v and
                            (e.u == v or e.v == v)]
                best = self.oracle.minset(outgoing, key=lambda e: (e.label, e.ident))
                if best is not None:
                    selected.add(best.ident)
            dsu = DSU(vertices)
            for ident in selected:
                e = next(e for e in arcs if e.ident == ident)
                dsu.join(e.u, e.v)
            roots = {v: dsu.find(v) for v in vertices}
            boruvka.update(selected)
            arcs = [Edge(e.ident, roots[e.u], roots[e.v], e.label)
                    for e in arcs if roots[e.u] != roots[e.v]]
            vertices = tuple(sorted(set(roots.values())))
            if not arcs:
                return boruvka

        labels = list(dict.fromkeys(e.label for e in arcs))
        sampled_labels = {w for w in labels if self.rng.getrandbits(1)}
        sample = [e for e in arcs if e.label in sampled_labels]
        sampled_forest = self.solve(sample, vertices) if sample else set()
        sample_arcs = {e.ident: e for e in sample}

        dsu = DSU(vertices)
        tree = defaultdict(list)
        for ident in sampled_forest:
            e = sample_arcs[ident]
            dsu.join(e.u, e.v)
            tree[e.u].append((e.v, e.label))
            tree[e.v].append((e.u, e.label))

        def path(u, v):
            todo = deque([(u, None, ())])
            seen = {u}
            while todo:
                x, parent, labels_on_path = todo.popleft()
                if x == v:
                    return labels_on_path
                for y, label in tree[x]:
                    if y not in seen:
                        seen.add(y)
                        todo.append((y, x, labels_on_path + (label,)))
            raise AssertionError("sample forest path missing")

        # Keep a whole label if at least one edge has no strictly earlier
        # sampled-label path between its endpoints.
        by_label = defaultdict(list)
        for e in arcs:
            by_label[e.label].append(e)
        kept = set()
        for label, group in by_label.items():
            all_paths = []
            disconnected = False
            for e in group:
                if dsu.find(e.u) != dsu.find(e.v):
                    disconnected = True
                else:
                    all_paths.extend(path(e.u, e.v))
            if disconnected:
                kept.add(label)
            elif all_paths and self.oracle.at_most(
                    label, self.oracle.maxset(all_paths)):
                kept.add(label)

        # Independent direct check, intentionally outside comparison counts:
        # earlier sampled edges connect the ends exactly when all path labels
        # are strictly cheaper than this label.
        direct = set()
        for label, group in by_label.items():
            earlier = DSU(vertices)
            for e in sample:
                if e.label < label:
                    earlier.join(e.u, e.v)
            if any(earlier.find(e.u) != earlier.find(e.v) for e in group):
                direct.add(label)
        assert kept == direct, (kept, direct, arcs, sample)
        self.stats['filter_checks'] += 1
        self.stats['labels_seen'] += len(by_label)
        self.stats['labels_kept'] += len(kept)
        self.stats['labels_dropped'] += len(by_label) - len(kept)

        # The sample forest is only a filter certificate. Recurse on every
        # retained label on the same post-Boruvka quotient.
        rest = [e for e in arcs if e.label in kept]
        remainder = self.solve(rest, vertices) if rest else set()
        return boruvka | remainder


def kruskal(edges, vertices):
    dsu = DSU(vertices)
    chosen = set()
    for e in sorted(edges, key=lambda e: (e.label, e.ident)):
        if dsu.join(e.u, e.v):
            chosen.add(e.ident)
    return chosen


def check_case(vertices, edges, rng):
    oracle = Oracle()
    stats = defaultdict(int)
    solver = Solver(rng, oracle, stats)
    answer = solver.solve(edges, vertices)
    expected = kruskal(edges, vertices)
    assert answer == expected, (vertices, edges, answer, expected)
    return oracle.comparisons, stats


def main():
    rng = Random(761204)
    comparisons = 0
    aggregate = defaultdict(int)
    cases = 0
    special = [Edge(i, *triple) for i, triple in enumerate((
        (0, 0, 0), (0, 1, 3), (0, 1, 3), (1, 2, 1), (2, 3, 2),
        (3, 4, 1), (4, 5, 4), (5, 6, 0), (6, 7, 2), (7, 8, 1),
        (8, 9, 3), (9, 10, 2), (10, 11, 4), (0, 11, 3), (2, 8, 2),
        (1, 9, 1), (4, 10, 3), (3, 7, 0)))]
    assert any(e.u == e.v for e in special)
    assert len({(e.u, e.v) for e in special}) < len(special)
    assert len({e.label for e in special}) < len(special)
    # Dyadic path weights force many successive contraction rounds.
    deep = [Edge(i, i-1, i, (i & -i).bit_length()) for i in range(1, 257)]
    for size, edges in [(12, special), (257, deep)]:
        count, stats = check_case(tuple(range(size)), edges, rng)
        if size == 257:
            assert stats['filter_checks'] >= 3
        comparisons += count
        cases += 1
        for k, v in stats.items():
            aggregate[k] += v
    for _ in range(300):
        n = rng.randrange(8, 25)
        vertices = tuple(range(n))
        m = rng.randrange(2 * n, 6 * n)
        edges = [Edge(i, rng.randrange(n), rng.randrange(n), rng.randrange(5))
                 for i in range(m)]
        count, stats = check_case(vertices, edges, rng)
        comparisons += count
        cases += 1
        for k, v in stats.items():
            aggregate[k] += v
    assert aggregate['labels_dropped'] > 0, "no recursive filtering exercised"
    assert aggregate['filter_checks'] > 0
    print(f"passed {cases} multigraphs; {comparisons} oracle comparisons; "
          f"{aggregate['filter_checks']} filters, "
          f"{aggregate['labels_dropped']} labels discarded")


if __name__ == '__main__':
    main()
