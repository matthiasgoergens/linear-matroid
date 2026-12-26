"""Finite checks for rank loss and the upper triangular packet reduction."""
from itertools import combinations, permutations, product
from random import Random

from check_boundary import greedy


def rank(cols, labels):
    return len(greedy(cols, (), labels))


def staircase(s, mask):
    return min(i + (mask >> (2*i)).bit_count() for i in range(s+1))


def errors(cols):
    s = len(cols)//2
    e = f = 0
    for mask in range(1 << (2*s)):
        diff = rank(cols, [i for i in range(2*s) if mask >> i & 1]) - staircase(s, mask)
        e, f = max(e, diff), max(f, -diff)
    assert s < 2*(f+1)*(2*e+f+2)
    return e, f


def packet(original):
    # First r rows and last m-r columns recover the old coordinates
    # after contracting the last m-r rows and deleting the first r columns.
    m = len(original)
    basis = sorted(greedy(original, (), range(m)))
    rest = sorted(set(range(m)) - set(basis))
    r = len(basis)
    coords = {0: 0}
    for j, i in enumerate(basis):
        coords.update({x ^ original[i]: a | (1 << j) for x, a in coords.items()})
    pairs = []
    for i in range(m):
        pairs.extend([1 << i, (1 << i) | (0 if i < r else coords[original[rest[i-r]]])])
    pos = {x: 2*j + int(j >= r) for j, x in enumerate(basis + rest)}
    return pairs, pos, list(range(2*r, 2*m, 2))


def assemble(original, t, rng):
    block, _, _ = packet(original)
    m = len(original)
    return [(v << (i*m)) | rng.getrandbits(i*m) for i in range(t) for v in block]


def recovery(original, t, rng):
    cols = assemble(original, t, rng)
    m = len(original)
    _, pos, contract = packet(original)
    s = t*m
    for i in range(s):
        assert rank(cols, range(2*i+1)) == rank(cols, range(2*i+2)) == i+1
    if s <= 9:
        for choice in product(range(2), repeat=s):
            assert rank(cols, [2*j+b for j, b in enumerate(choice)]) == s
        assert errors(cols)[0] == 0
    for i in range(t):
        start = 2*m*i
        frozen = list(range(start)) + [start+j for j in contract]
        for perm in permutations(range(m)):
            winners = greedy(cols, frozen, [start+pos[x] for x in perm])
            assert winners == {start+pos[x] for x in greedy(original, (), perm)}


def force_losses(cols, e, rounds):
    # Explicit adversarial basis construction. Find the smallest circuit
    # in the contracted pool by enumerating t-sets at these small sizes.
    p = 0
    chosen = []
    for i in range(rounds):
        t = 2*(e+i+1)
        assert 2*(p+2*t) <= len(cols)
        fixed = chosen + list(range(2*p+2*t, 2*p+4*t, 2))
        pool = list(range(2*p, 2*p+2*t, 2)) + list(range(2*p+2*t+1, 2*p+4*t, 2))
        p += 2*t
        chosen = next(fixed+list(b) for b in combinations(pool, t)
                      if rank(cols, fixed+list(b)) <= p-i-1)
        assert staircase(p, sum(1 << j for j in chosen)) == p


def tail():
    # At m=1 and s=4 enumerate the complete distribution of the
    # independent random lifts, testing each fixed S-basis separately.
    s = 4
    bases = [b for b in combinations(range(2*s), s)
             if staircase(s, sum(1 << j for j in b)) == s]
    hist = [[0]*(s+1) for _ in bases]
    total = 0
    for cols in product(*(range(1 << i, 2 << i) for i in range(s) for _ in range(2))):
        total += 1
        for h, b in zip(hist, bases):
            h[s-rank(cols, b)] += 1
    from math import comb
    for h in hist:
        for j in range(1, s+1):
            assert sum(h[j:]) * (1 << (j*(j-1)//2)) <= total*comb(s, j)
    return total, len(bases)


if __name__ == '__main__':
    rng = Random(9927)
    for example, t in [([0], 4), ([1], 4), ([0, 0], 3), ([1, 2, 3], 3),
                       ([1, 2, 3, 0, 2], 3), ([1, 2, 4, 3, 5, 6, 7], 2)]:
        recovery(example, t, rng)
    for _ in range(80):
        force_losses(assemble([0, 1, 1, 2], 10, rng), 0, 4)
    print('6 packet examples, 80 four-step loss witnesses. Lifts and bases:', tail())
