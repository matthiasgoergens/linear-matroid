"""Exercise sorted-chain compression, weighted probes and extreme completions."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from sorted_minor import _compress, _contract, _forecast, solve_sorted


def check(rank, seq, listed, probes, rng, stats):
    ground = set(seq)
    outside = ground-listed
    chain = [x for x in seq if x in listed]
    actual = scan(rank, set(), seq)
    fixed, active = _compress(rank, outside, chain)
    assert fixed <= actual and actual & listed <= fixed | set(active)
    residual = _contract(rank, fixed)
    order = lambda domain: sorted(domain, key=seq.index)
    cap = 6 if probes is None else probes
    charges = []

    def before(x, y):
        assert x in active and y in outside
        charges.append((x, y))
        return seq.index(x) < seq.index(y)

    guess, late, marks = _forecast(residual, outside, active, before, cap)
    assert len(charges) <= cap*len(outside)
    assert cap*len(marks) <= 2*len(outside)+len(active)
    mistakes = (late-guess) & set(active)
    assert guess & set(active) <= actual & set(active) <= late & set(active)
    assert len(mistakes) <= len(marks) and marks <= outside-late
    stats['cases'] += 1
    stats['wrong'] += bool(mistakes)
    stats['positive'] += bool(mistakes and cap)

    charges.clear()
    sizes = []
    def solve(minor, domain):
        assert minor(set()) == 0
        if not sizes:
            assert domain == outside | mistakes
        sizes.append(len(domain))
        return scan(minor, set(), order(domain))

    assert solve_sorted(rank, ground, chain, solve, before, probes=probes) == actual
    assert len(charges) <= cap*len(outside)
    assert len(sizes) <= 1
    if probes is None:
        assert 2*sum(sizes) <= 3*len(outside)


def main():
    rng = Random(41420)
    stats = Counter()
    for cols in ([1, 1, 2, 2], [0, 1, 2, 3]):
        for seq in permutations(range(4)):
            for mask in range(16):
                for probes in (0, 1, None):
                    check(lambda a: len(greedy(cols, (), a)), seq,
                          {x for x in seq if mask >> x & 1}, probes, rng, stats)
    for i in range(1000):
        n = 8 if i % 3 == 0 else rng.randrange(11)
        width = rng.randrange(1, 7)
        cols = [rng.getrandbits(width) for _ in range(n)]
        seq = rng.sample(range(n), n)
        listed = {x for x in seq if rng.randrange(2)}
        @lru_cache(None)
        def cache(a):
            return len(greedy(cols, (), a))
        rank = (vamos if i % 3 == 0 else lambda a: min(n//2, len(a))
                if i % 3 == 1 else cache(frozenset(a)))
        check(rank, seq, listed, rng.choice([0, 1, 2, None]), rng, stats)
    # Three probes per row can leave genuine ambiguity even on U(4,8).
    before = stats['positive']
    check(lambda a: min(4, len(a)), list(range(8)), set(range(4,8)),
          3, rng, stats)
    assert stats['positive'] == before+1
    print(stats['cases'], 'sorted-minor checks,', stats['wrong'],
          'nonempty uncertainty sets,', stats['positive'], 'after positive probe caps')


if __name__ == '__main__':
    main()
