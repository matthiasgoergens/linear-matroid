"""Rank-order simulation of the pair threshold algorithm.

Explicit set scans stand in for the sparse comparison reporter.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

NEG = -1
INF = 10**9


def tagged(graphs, tags, pilot, first_only, stats):
    """Report b with tag[b] < t and a cheap neighbour, or just find one."""
    out = {}
    for t, edges in graphs.items():
        # All tag prices and the pilot keys are already jointly ordered.
        bs = {b for _, b in edges if b in tags}
        price = {b: max(tags[b], min((a for a, v in edges if v == b and a in pilot),
                                     default=INF)) for b in bs}
        # The actual search is exponential then binary in sorted price order.
        known = {b for b in bs if price[b] < t}
        if first_only and known:
            out[t] = known
            continue
        rest = bs-known
        q = min((price[b] for b in rest), default=INF)
        assert q >= t
        eligible = {a for a, b in edges if b in rest and tags[b] < q}
        candidates = {a for a in eligible if a < q}
        assert candidates.isdisjoint(pilot)
        stats['candidates'] += len(candidates)
        cheap = {a for a in candidates if a < t}
        out[t] = known | {b for a, b in edges if a in cheap and b in rest and tags[b] < t}
        assert out[t] == {b for a, b in edges if a < t and b in tags and tags[b] < t}
    return out


def solve(graphs, A, B, sample_b, sample_a, sample_t, second_a, rng, stats):
    first = tagged(graphs, {b: b for b in sample_b}, sample_a, True, stats)
    yes = {t for t in graphs if first[t]}
    live = graphs.keys()-yes
    pilot = live & sample_t
    tags = dict.fromkeys(B, NEG)
    remaining = set(A)
    charged = 0
    for t in sorted(pilot, reverse=True):
        for b in rng.sample(B, len(B)):
            if tags[b] != NEG:
                continue
            hit = False
            for a in A:
                if (a, b) in graphs[t] and a in remaining:
                    charged += 1
                    if a < t:
                        hit = True
                        break
                    remaining.remove(a)
            if hit:
                if b < t:
                    yes.add(t)
                    break
                tags[b] = t
    assert charged <= len(A)+len(B)+len(pilot)
    assert all(tags[b] < b for b in B)
    tail = tagged({t: graphs[t] for t in live-pilot}, tags, second_a, False, stats)
    yes.update(t for t, bs in tail.items() if any(b < t for b in bs))
    assert yes == {t for t, edges in graphs.items() if any(max(a, b) < t for a,b in edges)}
    stats['hits'] += sum(map(len, tail.values()))
    stats['cases'] += 1


if __name__ == '__main__':
    rng = Random(531)
    stats = Counter()
    for perm in permutations(range(6)):
        A, B, T = perm[:2], perm[2:4], perm[4:]
        pairs = list(product(A, B))
        for mask in range(256):
            graphs = {t: {e for j,e in enumerate(pairs) if mask >> (4*i+j) & 1}
                      for i,t in enumerate(T)}
            def draw(L):
                return {x for x in L if rng.randrange(2)}
            solve(graphs, A, B, draw(B), draw(A), draw(T), draw(A), rng, stats)
    for size in (8,32,80):
        for _ in range(60):
            perm = rng.sample(range(3*size), 3*size)
            A, B, T = perm[:size], perm[size:2*size], perm[2*size:]
            p = rng.choice((1/size, 0.1, 0.5))
            graphs = {t: {(a,b) for a in A for b in B if rng.random() < p
                          and (max(a,b) > t or rng.random() < 1/size)}
                      for t in T}
            def sample(L):
                return {x for x in L if rng.randrange(size.bit_length()) == 0}
            solve(graphs, A, B, sample(B), sample(A), sample(T), sample(A), rng, stats)
    print(stats)
