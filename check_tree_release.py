"""Test truncated boundary lists on aligned laminar release trees.
The full global optimum is supplied. Sorting is for reference and fallback.
"""
from random import Random
from math import isqrt


def check(rng, n):
    order = rng.sample(range(n), n)
    w = rng.sample(range(n), n)
    tree = {}
    def grow(a, b):
        kids = [] if b-a == 1 else [grow(a, (a+b)//2), grow((a+b)//2, b)]
        cap = rng.randrange(b-a+1) if kids else 1
        tree[a,b] = (kids, cap, set(order[a:b]))
        return a,b
    root = grow(0, n)
    def greedy(v, weights):
        kids, cap, labels = tree[v]
        pool = [x for u in kids for x in greedy(u, weights)] if kids else list(labels)
        return sorted(pool, key=weights.__getitem__)[:cap]
    B = set(greedy(root, rng.sample(range(n), n)))
    G = set(greedy(root, w))
    lists = {}
    failures = 0
    for v, (kids, cap, labels) in tree.items():
        s = len(labels)
        h = isqrt(isqrt(s**3))
        g, k = len(G & labels), len(B & labels)
        full = greedy(v, w)
        assert set(full[:g]) == G & labels
        assert k <= len(full)
        if kids:
            bands = []
            for sign, need in [(-1, min(h, g)), (1, min(h, len(full)-g))]:
                bins = [lists[u][sign] for u in kids]
                out = sorted([x for xs, _ in bins for x in xs],
                             key=lambda x: sign*w[x])[:need]
                if any(more and xs[-1] in out for xs, more in bins):
                    failures += 1
                    out = (full[:g][::-1] if sign == -1 else full[g:])[:need]
                bands.append(out)
            left, right = bands
        else:
            left, right = full[:g], full[g:]
        assert left == full[:g][::-1][:h] and right == full[g:g+h]
        lists[v] = {-1: (left, g > h), 1: (right, len(full)-g > h)}
        answer = (G & labels) - set(left[:max(g-k, 0)]) | set(right[:max(k-g, 0)])
        if abs(k-g) > h:
            failures += 1
            answer = set(full[:k])
        fixed = B-labels
        for x in sorted(labels, key=w.__getitem__):
            if all(len((fixed | {x}) & scope) <= lim for _, lim, scope in tree.values()):
                fixed.add(x)
        assert fixed & labels == answer
    return failures


if __name__ == '__main__':
    rng = Random(890)
    print('Fallback events:', sum(check(rng, rng.randrange(2, 50)) for _ in range(1000)))
