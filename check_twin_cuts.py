"""Exercise the first-separation decoder and both local distance tests."""
from itertools import combinations, product
from random import Random


def double_centres(centres, cuts, stop, radii, factor):
    # No knowledge of the actual radius vector here.
    possible = []
    for i, t in zip(centres, stop):
        candidates = [d for d in radii if abs(cuts[t]-i) <= d and
                      all(abs(c-i) >= d for c in cuts[:t])]
        possible.append(candidates)
    for d in radii[:-1]:
        buckets = {}
        for i, t, choices in zip(centres, stop, possible):
            if d in choices and max(choices) > d:
                buckets.setdefault(i // ((factor-1)*d), []).append((i, t))
        for group in buckets.values():
            assert len({t for _, t in group}) == 1
            assert len(group) <= 2*d+1
    return possible


def split(centres, true_radii, rng):
    # A cut is between consecutive labels. Equal coordinates are allowed.
    labels = sorted((i+s*d, rng.random(), i) for i, d in zip(centres, true_radii)
                    for s in (-1, 0, 1))
    cuts, stop = [], {}

    def walk(items):
        if not items:
            return
        k = rng.randrange(1, len(items))
        first = {i for _, _, i in items[:k]}
        last = {i for _, _, i in items[k:]}
        for i in first & last:
            stop[i] = len(cuts)
        cuts.append(rng.choice((items[k-1][0], items[k][0])))
        walk([x for x in items[:k] if x[2] not in last])
        walk([x for x in items[k:] if x[2] not in first])

    walk(labels)
    return cuts, [stop[i] for i in centres]


def local_dist(rows, g):
    h = len(rows)
    for k in range(1, g):
        for ids in combinations(range(h), k):
            y = 0
            for i in ids:
                y ^= rows[i]
            if k + min(y.bit_count(), h-y.bit_count()) < g:
                return False
    return True


def main():
    rng = Random(387)
    trials = ambiguities = hits = 0
    for factor in (3, 6, 16):
        radii = [1, factor, factor**2]
        for actual in product(radii, repeat=6):
            centres = list(range(6))
            cuts, stop = split(centres, actual, rng)
            lists = double_centres(centres, cuts, stop, radii, factor)
            assert all(d in opts for d, opts in zip(actual, lists))
            ambiguities += sum(len(xs) > 1 for xs in lists)
            hits += len(lists)
            trials += 1
    assert 0 < ambiguities < hits
    print(trials, 'cut trees,', hits, 'centres,', ambiguities, 'ambiguous')
    # A full bucket grid. With two widely spaced radii, force the
    # extreme ambiguity near a first cut right down the middle.
    factor = 128
    centres = list(range(factor**2))
    for cuts in ([factor**2//2, *centres], [*centres], centres[::-1]):
        # An arbitrary ordering of spatial cuts, accelerated by storing
        # the earliest cut touching each centre.
        time = {}
        for j, c in enumerate(cuts):
            for i in range(c-1, c+2):
                time.setdefault(i, j)
        # Use only active groups to keep the direct decoder test short.
        ids = centres[::37]
        lists = double_centres(ids, cuts, [time[i] for i in ids], [1, factor], factor)
        assert all(1 in opts for opts in lists)
        assert sum(len(xs)>1 for xs in lists) <= 3*((len(centres)+factor-2)//(factor-1))
    h, g = 64, 4
    rows = [rng.getrandbits(h) for _ in range(h)]
    cols = [sum(((a >> j) & 1) << i for i, a in enumerate(rows)) for j in range(h)]
    assert local_dist(rows, g) and local_dist(cols, g)
    assert not local_dist([2**h-1] + rows[1:], g)
    assert not local_dist([cols[0]]*2 + cols[2:], g)
    print('both distance tests passed, all-ones and duplicate mutants rejected')


if __name__ == '__main__':
    main()
