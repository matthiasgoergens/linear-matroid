"""Compare dual releases with brute-force insertion witnesses, including padding."""
from itertools import combinations, product
from random import Random


def greedy(cols, order):
    pivots, basis = {}, set()
    for i in order:
        v = cols[i]
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                basis.add(i)
                break
            v ^= pivots[j]
    return basis


def check(cols, sample):
    n = len(cols)
    ground = set(range(n))
    out = ground - sample
    wins = greedy(cols, sorted(sample))
    pad = list(range(n, 2*n))
    all_cols = cols + cols
    basis = greedy(all_cols, sorted(wins)+pad)
    assert len(basis) == len(greedy(cols, range(n)))
    # Form an explicit binary dual by expressing outsiders in basis coordinates.
    B, D = sorted(basis), sorted(out)
    dual = {i: 1 << j for j, i in enumerate(D)}
    span = {0: 0}
    for i in B:
        span.update({v ^ all_cols[i]: mask | 1 << i for v, mask in span.items()})
    for i in B:
        dual[i] = sum(dual[x] for x in D if span[cols[x]] >> i & 1)
    reported = sample - wins
    victims = set()
    for size in range(min(3, len(D))+1):
        for extra in combinations(D, size):
            live = basis.union(extra)
            keep = sum(dual[x] for x in extra)
            new = greedy({i: dual[i] & keep for i in live}, sorted(live, reverse=True))
            assert new == live - greedy(all_cols, sorted(live))
            reported.update(new & ground)
            real = sample.union(extra)
            victims.update(real - greedy(cols, sorted(real)))
        assert reported == victims
    assert not reported.intersection(greedy(cols, range(n)))
    return bool(basis-set(wins))


if __name__ == '__main__':
    rng = Random(9397)
    count = padded = 0
    for cols in product(range(4), repeat=4):
        for mask in range(16):
            padded += check(list(cols), {i for i in range(4) if mask >> i & 1})
            count += 1
    for _ in range(1000):
        n = rng.randrange(4, 14)
        rank = rng.randrange(1, n)
        padded += check([rng.getrandbits(rank) for _ in range(n)],
                        {i for i in range(n) if rng.randrange(2)})
        count += 1
    print(f'{count} instances passed including {padded} nonspanning samples')
