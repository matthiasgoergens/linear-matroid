"""Enumerate cover schedules on small binary and Vámos split trees."""
from collections import Counter
from functools import lru_cache
from random import Random
from check_batch_repair import greedy, scan, vamos
from check_switch_cover import cover


def trial(rng, cols, order):
    @lru_cache(None)
    def value(S):
        return vamos(S) if cols is None else len(greedy(cols, (), S))

    def rank(S):
        return value(frozenset(S))

    words = [[] for x in order]
    conflicts = []
    stats = Counter(trees=1)

    def tree(A, fixed):
        if len(A) == 1:
            return scan(rank, fixed, list(A))
        B = scan(rank, fixed, rng.sample(sorted(A), len(A)))
        L = set(rng.sample(sorted(A), rng.randrange(1, len(A))))
        R = A-L
        edges = []
        for i in A:
            words[i].append(i in B)
        for b in B:
            for x in A-B:
                if (b in L) == (x in L) or order.index(b) < order.index(x):
                    continue
                if rank(fixed | (B-{b}) | {x}) == len(fixed)+len(B):
                    conflicts.append(((b,len(words[b])-1),(x,len(words[x])-1)))
                    edges.append((b,x))
        stats['separate'] += cover(edges, dict.fromkeys(A, 1))
        return tree(L, fixed | (B-L)) | tree(R, fixed | (B-R))

    E = set(order)
    result = tree(E, set())
    optimum = scan(rank, set(), order)
    assert len(result) == len(optimum)
    stats["dependent"] += rank(result) < len(result)
    # A constant sign run needs just one vertex. For variable signs
    # find the cheapest union of periods covering the selected times.
    def vertex(e):
        x, j = e
        return x, sum(a != b for a,b in zip(words[x], words[x][1:j+1]))

    runs = {(vertex(a),vertex(b)) for a,b in conflicts}
    run = cover(runs, dict.fromkeys({x for pair in runs for x in pair}, 1))

    @lru_cache(None)
    def price(x, times):
        if not times:
            return 0
        start = times[0]
        def term(k, stop):
            w = words[x][start:stop+1]
            flips = sum(a != b for a,b in zip(w, w[1:]))
            # Extend through the last split when its sign persists.
            free = all(v == w[-1] for v in words[x][stop:])
            return 1 + (flips + int(not free))//2 + price(x,times[k+1:])
        return min(term(k,j) for k,j in enumerate(times))

    def solve(chosen, todo):
        if not todo:
            return sum(price(x,tuple(sorted(j for i,j in chosen if i==x))) for x in order)
        return min(solve(chosen | {a}, [e for e in todo if a not in e]) for a in todo[0])

    best = solve(set(), conflicts)
    loss = len(result-optimum)
    assert loss <= best <= run <= stats['separate']
    stats.update(loss=loss, best=best, runs=run, beats=best < stats['separate'],
                 improved=best < run, tight=loss == best > 0)
    return stats


if __name__ == '__main__':
    rng = Random(35257)
    total = Counter()
    for i in range(5000):
        n = 8 if i%2 else rng.randrange(4, 10)
        cols = None if i%2 else [rng.getrandbits(n//2) for _ in range(n)]
        total.update(trial(rng,cols,rng.sample(range(n),n)))
    print(dict(total))
