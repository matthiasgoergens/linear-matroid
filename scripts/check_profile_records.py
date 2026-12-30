"""Check both constructions of the record identity on binary matroids."""
from itertools import permutations, product
from random import Random
from check_release_screen import greedy, subsets


def check(cols, order, r):
    b = frozenset(range(r))
    parts = subsets(b)
    f = {u: greedy(cols, order, b-u, set(order)) for u in parts}
    g = [x for x in order if x in f[b]]

    def profile(p):
        return [next(t for t in range(1, r+1) if x not in f[b-set(p[:t])]) for x in g]

    def nominees(j):
        return {i: next(iter(f[j | {i}]-f[j])) for i in b-j}

    def records(seq, skip):
        high = 0
        out = set()
        for x, v in zip(g, seq):
            if x not in skip and v > high:
                out.add(x)
                high = v
        return out

    for j in parts:
        votes = nominees(j)
        p = sorted(b-j, key=lambda i: order.index(votes[i])) + sorted(j)
        assert records(profile(p), f[j]) == set(votes.values())

    trials = trimmed = 0
    for p in permutations(b):
        seq = profile(p)
        for skip in subsets(g):
            i = high = 0
            j = set()
            chosen = set()
            for x, v in zip(g, seq):
                if x not in skip:
                    high = max(high, v)
                while i < high:
                    if g[seq.index(i+1)] in chosen:
                        j.add(p[i])
                    i += 1
                if v > high:
                    chosen.add(x)
            j.update(p[i:])
            assert f[frozenset(j)] == chosen <= skip
            assert records(seq, skip) <= set(nominees(frozenset(j)).values())
            trimmed += len(chosen) < len(skip)
            trials += 1
    return trials, trimmed


if __name__ == '__main__':
    rng = Random(71)
    results = []
    for r in (2, 3, 4):
        for extra in product(range(2**r), repeat=2):
            cols = [1 << i for i in range(r)] + list(extra)
            order = list(range(len(cols)))
            rng.shuffle(order)
            results.append(check(cols, order, r))
    print(len(results), 'matrices,', sum(t for t, _ in results), 'trials,',
          sum(d for _, d in results), 'trimmed skip sets')
