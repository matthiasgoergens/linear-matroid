"""Hidden-split decoder. Each ask call is a single comparison batch."""
from bisect import bisect_left
from itertools import combinations
from random import Random


def children(base, fixed):
    out = [base]
    for i in fixed:
        out = [y for x in out for y in (x, x | 1 << i)]
    return out


def decode(dims, ask, rng, fuse=False):
    nodes = [(0, list(range(dims[0])))]
    middle = {}
    for D, k in zip(dims, dims[1:]):
        batch, contests = [], []
        for base, coords in nodes:
            for i, j in combinations(coords, 2):
                rest = [z for z in coords if z != i and z != j]
                t = 3*D + 5
                if 2**len(rest) <= 2*t-1:
                    tests = children(base, rest)
                else:
                    mask = sum(1 << z for z in rest)
                    tests = [base | (rng.getrandbits(dims[0]) & mask)
                             for _ in range(2*t-1)]
                # a_x is 2x, b_x is 2x+1. True means i outranks j.
                contests.append((base, i, j, len(batch), len(tests)))
                batch.extend((2*(x | 1 << j), 2*(x | 1 << i)) for x in tests)
            if fuse and k == 1:
                for i in coords:
                    for x in children(base, [z for z in coords if z != i]):
                        middle[x, x | 1 << i] = len(batch)
                        batch.append((2*x, 2*(x | 1 << i)+1))
        answers = ask(batch)
        scores = {(b, i): 0 for b, coords in nodes for i in coords}
        for b, i, j, start, length in contests:
            winner = i if 2*sum(answers[start:start+length]) > length else j
            scores[b, winner] += 1
        new = []
        for b, coords in nodes:
            order = sorted(coords, key=lambda i: -scores[b, i])
            new.extend((x, order[-k:]) for x in children(b, order[:-k]))
        nodes = new
    edges = [(x, x | 1 << i) for x, (i,) in nodes]
    bits = ([answers[middle[e]] for e in edges] if middle else
            ask([(2*x, 2*y+1) for x, y in edges]))
    out = []
    for (x, y), bit in zip(edges, bits):
        out.extend([2*y, *sorted((2*x, 2*y+1), reverse=not bit), 2*x+1])
    return out


def reference(base, coords, dims, rng):
    if len(coords) == 1:
        x, y = 2*base, 2*(base | 1 << coords[0])
        return [y, *rng.sample([x, y+1], 2), x+1]
    order = rng.sample(coords, len(coords))
    k = dims[1]
    return [a for b in children(base, order[:-k])
            for a in reference(b, order[-k:], dims[1:], rng)]


def check():
    rng = Random(42)
    trials = 0
    for d in range(2, 11):
        for _ in range(25):
            dims = [d] + [k for k in range(d-1, 1, -1) if rng.randrange(2)] + [1]
            ref = reference(0, list(range(d)), dims, rng)
            for h in (0, 1, len(ref)//20):
                moved = set(rng.sample(ref, h))
                true = [x for x in ref if x not in moved]
                for x in moved:
                    true.insert(rng.randrange(len(true)+1), x)
                rank = {x: i for i, x in enumerate(true)}
                for fuse in (False, True):
                    sizes = []

                    def ask(pairs):
                        sizes.append(len(pairs))
                        return [rank[x] < rank[y] for x, y in pairs]

                    out = decode(dims, ask, rng, fuse)
                    assert len(sizes) == len(dims)-int(fuse)
                    assert sorted(out) == list(range(len(ref)))
                    tails = []
                    for x in out:
                        r = rank[x]
                        j = bisect_left(tails, r)
                        tails[j:j+1] = [r]
                    # Regression check on this seed, not a per-run guarantee.
                    assert len(out) - len(tails) <= 70*h
                    if not h:
                        assert out == true
                    if not fuse:
                        ordinary = out
                    # All these dimensions use complete faces.
                    if d <= 8:
                        assert ordinary == out
                    trials += 1
    print(trials, 'decoder trials passed')


if __name__ == '__main__':
    check()
