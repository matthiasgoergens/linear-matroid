"""Test two-way closure choice and repair. Simulate scans, not their batching."""
from collections import Counter
from functools import cache
from random import Random


def option(values, order):
    # Sets are bit masks. A key is outside the closure of s precisely when
    # it changes the answer on some superset of s.
    @cache
    def outside(s):
        if values[s]:
            return 0
        active = 0
        for v in order:
            if not s & v:
                active |= v if values[s | v] else outside(s | v)
        return active

    @cache
    def longest(seq):
        # Enumerate all legal subsequences in the given weight order.
        states = {0}
        for v in seq:
            states |= {s | v for s in states if outside(s) & v}
        return max(s.bit_count() for s in states)

    def scan(seq, sample, cap):
        chosen = 0
        for v in seq:
            if sample & v and outside(chosen) & v:
                chosen |= v
                if chosen.bit_count() == cap:
                    break
        return chosen

    return values, outside, longest, scan


def escape_check(side, seq, k, denominator):
    # Count all samples of the qualifying keys with exact integer weights.
    # Before jump k+1, failures have mean at most (k+1)(1-p)/p.
    _, outside, _, scan = side
    eligible = sum(seq)
    sample = eligible
    total = 0
    while True:
        chosen = scan(seq, sample, k + 1)
        if chosen.bit_count() <= k:
            escapes = (eligible & outside(chosen)).bit_count()
            total += escapes * (denominator - 1)**(len(seq) - sample.bit_count())
        if not sample:
            break
        sample = (sample - 1) & eligible
    assert total <= (k + 1) * (denominator - 1) * denominator**len(seq)


def check(edges, order, samples, stats, exhaustive=False):
    full = sum(order)
    f = [any(s & e == e for e in edges) for s in range(full + 1)]
    dual = [not f[full ^ s] for s in range(full + 1)]
    sides = option(f, order), option(dual, order)
    for i in range(len(order) + 1):
        seqs = order[:i], order[i:][::-1]
        k = min(side[2](seq) for side, seq in zip(sides, seqs))
        if exhaustive:
            for side, seq in zip(sides, seqs):
                for denominator in (1, 4, 16):
                    escape_check(side, seq, k, denominator)
        for stage, sample in enumerate(samples):
            cap = 2**(2**stage)
            if stage:
                assert 2**(2**(stage - 1)) <= k
            jumps = [side[3](seq, sample, cap) for side, seq in zip(sides, seqs)]
            j = min(range(2), key=lambda a: jumps[a].bit_count())
            chosen = jumps[j]
            if chosen.bit_count() == cap:
                continue
            assert chosen.bit_count() <= k
            values, outside, _, _ = sides[j]
            eligible = sum(seqs[j])
            assert not (eligible & sample & outside(chosen))
            errors = eligible & outside(chosen)
            report = chosen | errors
            assert outside(report) == outside(eligible)
            assert (values[report] != bool(j)) == f[sum(seqs[0])]
            stats['queries'] += 1
            stats['stage', stage] += 1
            stats['dual'] += j
            stats['nonempty repair'] += bool(errors)
            stats['changed answer'] += values[chosen] != values[report]
            break
        else:
            raise AssertionError('missing terminal sample')


if __name__ == '__main__':
    rng = Random(183)
    stats = Counter()
    # All families on three keys, including the empty family and empty edge.
    for mask in range(256):
        check([e for e in range(8) if mask >> e & 1], (1, 2, 4),
              [7, rng.randrange(8)], stats, exhaustive=True)
    for _ in range(1000):
        n = rng.randrange(1, 11)
        order = tuple(1 << i for i in rng.sample(range(n), n))
        edges = rng.sample(range(1, 1 << n), rng.randrange(1, min(1 << n, 20)))
        samples = [sum(v for v in order if rng.randrange(4**j) == 0) for j in range(3)]
        check(edges, order, samples, stats)
    # Force a possible deep run using a matching crossing the middle cut.
    check([17, 34, 68, 136], tuple(1 << i for i in range(8)), [255, 255, 0], stats)
    assert all(stats[t] for t in ('dual', 'changed answer', ('stage', 2)))
    print(dict(stats))
