"""Check compressed split discovery and the capped heavier-date requests.

Centroid path minima and capped spans use direct oracles. The reference
search instead visits every reachable vertex at each distinct threshold.
"""
from collections import Counter, defaultdict
from random import Random

from check_centroid_queries import centroid_pairs


def check(tree, external, rng, stats):
    n = len(tree) + 1
    adj = defaultdict(dict)
    for a, b, t in tree:
        adj[a][b] = adj[b][a] = t

    def flood(a, threshold):
        seen, todo = {a}, [a]
        while todo:
            i = todo.pop()
            for j, t in adj[i].items():
                if t >= threshold and j not in seen:
                    seen.add(j)
                    todo.append(j)
        return seen

    def dates(c):
        out = {c: len(external)}
        todo = [c]
        while todo:
            i = todo.pop()
            for j, t in adj[i].items():
                if j not in out:
                    out[j] = min(t, out[i])
                    todo.append(j)
        return out

    pairs = centroid_pairs(tree, list(range(n)))
    ancestors = {i: [] for i in range(n)}
    paths = {}
    for i, c in pairs:
        ancestors[i].append(c)
        if c not in paths:
            paths[c] = dates(c)
    buckets = defaultdict(lambda: defaultdict(set))
    for i in range(n):
        ancestors[i].append(i)
        for c in ancestors[i]:
            t = paths[c][i] if i != c else len(external)
            buckets[c][t].add(i)

    jobs = set()
    for i, j, z in tree:
        c = next(a for a in ancestors[i] if a == i or paths[a][i] >= z)
        jobs.add((c, z))
    expected = {(min(flood(i, z), key=lambda v: len(ancestors[v])), z)
                for i, j, z in tree}
    assert jobs == expected
    total_cap = total_light = 0
    for c, z in jobs:
        visible = buckets[c][z]
        hidden = flood(c, z+1)
        assert hidden | visible == flood(c, z)
        parts = {frozenset(flood(i, z+1)) for i in visible}
        if len(parts) == 1 and not external[z]:
            continue
        d = max(external[z], max(map(len, parts)))
        # Simulate any spanning set for the truncated weighted count.
        heavier = [t for t in buckets[c] if t > z]
        rng.shuffle(heavier)
        reported = set()
        for t in heavier:
            reported.update(buckets[c][t])
            if len(reported) >= d:
                break
        if len(reported) < d:
            assert reported == hidden
            stats['exposed'] += 1
        else:
            assert len(hidden) >= d
            stats['capped'] += 1
        total_cap += min(d, len(hidden))
        sizes = list(map(len, parts)) + [len(hidden), external[z]]
        sizes.remove(max(sizes))
        total_light += sum(sizes)
        assert sum(sizes) <= sum(x*(sum(sizes)-x) for x in sizes)
        stats['active'] += 1
    assert total_cap <= total_light
    stats['trees'] += 1


if __name__ == '__main__':
    rng = Random(140572)
    stats = Counter()
    for n in range(2, 90):
        for _ in range(15):
            m = rng.randint(1, n)
            external = [rng.choice([0, 0, 1, rng.randint(2, n)]) for _ in range(m)]
            tree = [(i, rng.randrange(i), rng.randrange(m)) for i in range(1, n)]
            check(tree, external, rng, stats)
    print(dict(stats))
