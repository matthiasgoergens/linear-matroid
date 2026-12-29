"""Deterministic gap accounting. No sampling probability is tested here."""
from itertools import product
from random import Random


def matching(edges):
    """Sorted augmenting paths, certified by a cover of the same size."""
    adj = {}
    for u, v in sorted(edges):
        adj.setdefault(u, []).append(v)
    owner = {}

    def take(u, seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if v not in owner or take(owner[v], seen):
                    owner[v] = u
                    return True
        return False

    for u in adj:
        take(u, set())
    reached = set(adj) - set(owner.values())
    for u in list(reached):
        seen = set()
        assert not take(u, seen)
        reached.update(owner[v] for v in seen)
    cover = (set(adj) - reached) | {v for u in reached for v in adj[u]}
    assert len(cover) == len(owner) == len(set(owner.values()))
    assert all(u in cover or v in cover for u, v in edges)
    return {(u, v) for v, u in owner.items()}, cover


def audit(m, edges, sample, chain, threshold, q):
    assert chain <= sample <= set(range(m))
    assert all(0 <= u < v < m for u, v in edges)
    assert not ({u for u, v in edges} & {v for u, v in edges})

    def inside(lo, hi):
        return {(u, v) for u, v in edges if lo <= u and v < hi}

    cuts = [-1, *sorted(chain), m]
    measured, large = set(), {}
    for a, b in zip(cuts, cuts[1:]):
        gap = inside(a+1, b)
        measured.update((u, v) for u, v in gap if u in sample and v in sample)
        h = len(matching(gap)[0])
        if h >= threshold:
            large[a+1, h] = b

    cover = matching(measured)[1]
    canonical, failed = {}, set()
    for lo in range(m):
        h = 0
        for end in range(lo+1, m+1):
            pairs = matching(inside(lo, end))[0]
            if len(pairs) == h:
                continue
            assert len(pairs) == h + 1
            h += 1
            if h < threshold:
                continue
            eligible = sample & {x for e in pairs for x in e}
            chords = {(u, v) for u, v in edges if u in eligible and v in eligible}
            induced = matching(chords)[0]
            canonical[lo, h] = end, induced
            if q*len(induced) < h:
                failed.add((lo, h))

    charged = set()
    for key, stop in large.items():
        end, induced = canonical[key]
        assert end <= stop
        if key not in failed:
            for u, v in induced:
                assert (u, v) in measured
                x = u if u in cover else v
                assert x in cover and x not in charged
                charged.add(x)
    total = sum(h for _, h in large)
    assert total <= q*len(cover) + sum(h for _, h in failed)
    return len(large.keys() - failed), len(large.keys() & failed)


if __name__ == '__main__':
    results = []
    for m in range(1, 5):
        for roles in product(range(2), repeat=m):
            possible = [(u, v) for u in range(m) for v in range(u+1, m)
                        if roles[u] < roles[v]]
            for mask in range(1 << len(possible)):
                edges = {e for i, e in enumerate(possible) if mask >> i & 1}
                for tags in product(range(3), repeat=m):
                    sample = {i for i, tag in enumerate(tags) if tag}
                    chain = {i for i, tag in enumerate(tags) if tag == 2}
                    results.append(audit(m, edges, sample, chain, 1, 2))

    rng = Random(812)
    for _ in range(350):
        m = rng.randint(5, 18)
        sources = {i for i in range(m) if rng.randrange(2)}
        edges = {(u, v) for u in sources for v in range(u+1, m)
                 if v not in sources and rng.randrange(2)}
        sample = {i for i in range(m) if rng.randrange(2)}
        chain = {i for i in sample if not rng.randrange(4)}
        results.append(audit(m, edges, sample, chain, rng.randint(1, 3), rng.randint(1, 5)))

    # A chord alone witnesses the first gap. The second has no sampled pair.
    square = set(product(range(2), range(2, 4)))
    assert (0, 2) not in matching(square)[0]
    assert audit(9, square | {(5, 7), (6, 8)}, {0, 2, 4}, {4}, 2, 2) == (1, 1)
    # A long star gap has matching number only one.
    assert audit(64, {(0, i) for i in range(1, 64)}, {1, 3}, set(), 2, 3) == (0, 0)
    good, bad = map(sum, zip(*results))
    print(f"{len(results)} exhaustive and random cases plus two fixtures passed, "
          f"{good} successful and {bad} failed gap tests.")
