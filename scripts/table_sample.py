"""Find the union of first differences. Only least and greatest see priorities.
Both take a batch of nonempty sets and return one column per set, in order.
"""
from itertools import combinations
from math import ceil, log2


def sampled_split(rows, columns, least, greatest, rng, base=64, schedule=None):
    columns = tuple(columns)
    unique = {}
    for i, row in enumerate(rows):
        unique[tuple(row[c] for c in columns)] = i
    groups = [list(unique.values())] if len(unique) > 1 else []
    output = set()
    bound = len(unique)

    def diff(i, j, domain):
        return {c for c in domain if rows[i][c] != rows[j][c]}

    def all_pairs(cells):
        return [e for cell in cells for e in combinations(sorted(cell), 2)]

    while groups:
        if bound <= base:
            output.update(least([diff(i, j, columns) for i, j in all_pairs(groups)]))
            break
        g = ceil(log2(bound))
        rate, denominator, next_bound = (g*g, g, min(bound//2, g**4)) if schedule is None else schedule(bound)
        assert 1 <= next_bound < bound
        samples = [[x for x in cell if rng.randrange(rate) == 0] for cell in groups]
        pairs = all_pairs(samples)
        partial = [c for c in columns if rng.randrange(denominator) == 0]
        queries = {pair: diff(*pair, partial) for pair in pairs}
        live = [e for e in pairs if queries[e]]
        guesses = dict(zip(live, least([queries[e] for e in live]), strict=True))

        # Filter columns against ALL sampled pairs in one batch.
        keep = set(guesses.values())
        tests = {}
        for c in columns:
            if c in keep:
                continue
            touched = [e for e in pairs if rows[e[0]][c] != rows[e[1]][c]]
            if any(e not in guesses for e in touched):
                keep.add(c)
            elif touched:
                tests[c] = {guesses[e] for e in touched} | {c}
        for c, last in zip(tests, greatest(list(tests.values())), strict=True):
            if c != last:
                keep.add(c)
        first = dict(zip(pairs, least([diff(*e, keep) for e in pairs]), strict=True))
        output.update(first.values())

        def label(a, b):
            return first[min(a, b), max(a, b)]

        # Pairwise tournament with no weight queries.
        jobs = []
        children = []
        for idx, (cell, sample) in enumerate(zip(groups, samples)):
            if not sample:
                children.append(cell)
                continue
            for x in set(cell) - set(sample):
                best = sample[0]
                for candidate in sample[1:]:
                    c = label(best, candidate)
                    if rows[x][c] == rows[candidate][c]:
                        best = candidate
                jobs.append((idx, x, best))
        buckets = {}
        for (idx, x, a), c in zip(jobs, least([diff(x, a, columns) for _, x, a in jobs]),
                                  strict=True):
            output.add(c)
            buckets.setdefault((idx, c, rows[x][c]), []).append((x, a))

        # In one bucket at most (#anchors - 1) distinct split labels occur.
        for (_, c, _), entries in buckets.items():
            anchors = {a for _, a in entries}
            splitters = {label(a, b) for a, b in combinations(anchors, 2)} - {c}
            before = [s for s, u in zip(splitters, least([{c, s} for s in splitters]),
                                        strict=True) if u == s]
            cells = {}
            for x, a in entries:
                cells.setdefault(tuple(rows[a][s] for s in before), []).append(x)
            children.extend(cells.values())
        large = [cell for cell in children if len(cell) > next_bound]
        output.update(least([diff(*e, columns) for e in all_pairs(large)]))
        groups = [cell for cell in children if 1 < len(cell) <= next_bound]
        bound = next_bound
    return output
