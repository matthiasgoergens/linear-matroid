"""Find groups using only rank queries. A packet is a frozenset of labels."""
from fractions import Fraction
from itertools import combinations
from math import comb, log, ceil
from random import Random


def exact_scores(packets, rank):
    """Return the symmetric scores by enumerating contraction contexts."""
    out = {}
    n = len(packets)
    for i, j in combinations(range(n), 2):
        other = [a for h, a in enumerate(packets) if h != i and h != j]
        score = Fraction(0)
        for s in range(n - 1):
            # Twice the integral of t^(s+1) (1-t)^(n-s-1).
            coeff = Fraction(2, (n+1)*comb(n, s+1))
            for parts in combinations(other, s):
                c = frozenset().union(*parts)
                a, b = packets[i], packets[j]
                score += coeff*(rank(c | a)+rank(c | b)-rank(c)-rank(c | a | b))
        out[i, j] = out[j, i] = score
    return out


def observations(packets, rank, order):
    """All directed estimates from one permutation, scaled by (n+1)."""
    n = len(order)
    seen = frozenset()
    prev = 0
    for pos, i in enumerate(order, 1):
        seen |= packets[i]
        cur = rank(seen)
        for jp, j in enumerate(order, 1):
            if i != j:
                yield (i, j), 2*(cur-prev)*(pos - (n+1)*(jp < pos))
        prev = cur


def clusters(labels, rank, d, *, failure=None, rng=None):
    """Exact exponential mode by default. Give 0 < failure < 1 for sampling."""
    if d < 1 or (failure is not None and not 0 < failure < 1):
        raise ValueError('invalid size or failure probability')
    rng = rng or Random()
    packets = [frozenset([x]) for x in labels]
    n = len(packets)
    D = min(d, n)
    rounds = D.bit_length()-1
    while D >= 2 and len(packets) >= 2:
        t = Fraction(1, 2*D*(D+1))
        m = len(packets)
        if failure is None:
            w = exact_scores(packets, rank)
        else:
            trials = ceil(8*d*d*log(2*n*n*rounds/failure)/float(t*t))
            w = dict.fromkeys(((i, j) for i in range(m) for j in range(m) if i != j), 0)
            order = list(range(m))
            for _ in range(trials):
                rng.shuffle(order)
                for pair, value in observations(packets, rank, order):
                    w[pair] += value
            t *= trials*(m+1)
        # Connected components, skipping an oversized component in full.
        unseen = set(range(m))
        new = []
        while unseen:
            comp = [unseen.pop()]
            for i in comp:
                found = [j for j in unseen if max(w[i, j], w[j, i]) >= 2*t]
                comp.extend(found)
                unseen.difference_update(found)
            parts = [packets[i] for i in comp]
            union = frozenset().union(*parts)
            new.extend([union] if len(union) <= d else parts)
        packets = new
        D //= 2
    return packets
