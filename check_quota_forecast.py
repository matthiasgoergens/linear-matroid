"""Small exhaustive check of quota forecasts. Structural search is free."""
from itertools import permutations
from functools import cache


def rows_for_minor(rows, frozen, live, rank):
    return {(s & live, k + (frozen & ~s).bit_count() - rank(frozen))
            for s, k in rows}


def plan(rows, sample, scale, tolerance):
    # State is the final set of a shortest nested sequence of plausible rows.
    # Return None if the sample missed the concentration event and no path exists.
    path = {}
    seen = 0
    for i in range(len(sample) + 1):
        scores = [(k + scale * (seen & ~s).bit_count(), s) for s, k in rows]
        limit = min(scores)[0] + 2 * tolerance
        new = {}
        for cost, s in scores:
            if cost > limit:
                continue
            if not i:
                new[s] = (1, [s])
            else:
                candidates = [(h + (u != s), chain + [s])
                              for u, (h, chain) in path.items() if not u & ~s]
                if candidates:
                    new[s] = min(candidates)
        path = new
        if i < len(sample):
            seen |= 1 << sample[i]
    return min(path.values()) if path else None


def adaptive(rows, sample, scale, baseline):
    # The optimum tolerance changes only at an integer half-gap.
    options = {0}
    seen = 0
    for i in range(len(sample)+1):
        scores = [k + scale*(seen & ~s).bit_count() for s, k in rows]
        low = min(scores)
        options.update((v-low+1)//2 for v in scores)
        if i < len(sample):
            seen |= 1 << sample[i]
    candidates = []
    for d in options:
        res = plan(rows, sample, scale, d)
        if res:
            q, chain = res
            candidates.append((q*(d+baseline), q, chain))
    return min(candidates)[1:]


def forecast(path, sample, x, cheaper):
    if path is None:
        return False
    first = next((i for i, s in enumerate(path[1]) if s >> x & 1), None)
    if first is None:
        return True
    if not first:
        return False
    y = sample[first - 1]
    return x == y or cheaper(x, y)


def check(vectors):
    n = len(vectors)
    full = (1 << n) - 1

    @cache
    def rank(s):
        span = {0}
        for i, v in enumerate(vectors):
            if s >> i & 1:
                span |= {u ^ v for u in span}
        return len(span).bit_length() - 1

    flats = {(s, rank(s)) for s in range(full+1)
             if all(rank(s ^ (1 << i)) == rank(s) + (1 - (s >> i & 1))
                    for i in range(n))}
    # By renaming labels take contraction order 0,...,n-1.
    trials = comparisons = 0
    for order in permutations(range(n)):
        for i in range(n):
            frozen = (1 << i) - 1
            live = full ^ frozen
            rows = rows_for_minor(flats, frozen, live, rank)
            seq = [u for u in order if u >= i]
            price = {u: z for z, u in enumerate(seq)}
            cuts = [sum(1 << u for u in seq[:j]) for j in range(len(seq)+1)]
            true = [rank(frozen | p) - rank(frozen) for p in cuts]
            bits = [b-a for a, b in zip(true, true[1:])]
            best = plan(rows, seq, 1, 0)
            assert best
            for mask in range(-1, 1 << (n-i)):
                scale = 1 if mask == -1 else 2
                picked = mask << i
                sample = [u for u in seq if picked >> u & 1]
                # For a deterministic test, audit the smallest valid D.
                d = max(abs((p & ~s).bit_count() - scale*(picked & p & ~s).bit_count())
                        for p in cuts for s, _ in rows)
                path = adaptive(rows, sample, scale, 1)
                assert path and path[0] <= (1+d)*best[0]
                def compare(x, y):
                    nonlocal comparisons
                    comparisons += 1
                    return price[x] < price[y]
                err = 0
                for x, bit in zip(seq, bits):
                    old = comparisons
                    guess = forecast(path, sample, x, compare)
                    assert comparisons - old <= 1
                    gap = (picked & cuts[price[x]]).bit_count()
                    assert guess == (not (path[1][gap] >> x & 1))
                    err += guess != bit
                    trials += 1
                assert err <= 5*(1+d)**2*best[0]
                if scale == 1:
                    assert path[0] <= best[0]
    return trials, comparisons


def large_crossing():
    # A rank-one truncation of the direct sum of three uniform blocks.
    n = 600
    blocks = [((1 << 200)-1) << (200*i) for i in range(3)]
    caps = [40, 80, 160]
    rows = {(sum(b for i, b in enumerate(blocks) if mask >> i & 1),
             min(279, sum(k for i, k in enumerate(caps) if mask >> i & 1)))
            for mask in range(8)}
    seq = [200*i+j for j in range(200) for i in range(3)]
    price = {u: j for j, u in enumerate(seq)}
    sample = [x for x in seq if x%2 == 0]
    path = adaptive(rows, sample, 2, 4)
    assert path and path[0] >= 3
    hits = 0
    def compare(x, y):
        nonlocal hits
        hits += 1
        return price[x] < price[y]
    guesses = [forecast(path, sample, x, compare) for x in seq]
    truth = [x%200 < caps[x//200] and x != 559 for x in seq]
    errors = sum(a != b for a, b in zip(guesses, truth))
    assert 0 < hits <= n and errors <= 5*7**2
    print('crossing', path[0], 'runs', hits, 'comparisons', errors, 'errors')


if __name__ == '__main__':
    large_crossing()
    for v in [(1, 2, 3, 4, 5), (0, 1, 1, 2, 4), (1, 2, 3, 3, 2)]:
        print(v, check(v))
