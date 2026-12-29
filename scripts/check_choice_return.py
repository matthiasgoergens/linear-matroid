"""Two-way closure choice on nested samples. Simulate scans, not batching."""
from collections import Counter
from random import Random

from check_choice_span import option


def subsets(mask):
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & mask


def leave_one_out(outside, eligible, stats):
    # Enumerate every sample, recognising small generating sets by existence.
    n = eligible.bit_count()
    generators = {
        s: min(g.bit_count() for g in subsets(s) if not s & outside(g))
        for s in subsets(eligible)
    }
    for r in range(n + 1):
        for d in (2, 4, 8, 16):
            total = sum((eligible & outside(s)).bit_count() * (d - 1)**(n - s.bit_count())
                        for s, size in generators.items() if size <= r)
            assert total <= (r + 1) * (d - 1) * d**n
            stats['leave-one-out checks'] += 1


def trim(outside, span):
    required = outside(span)
    remaining = span
    while remaining:
        v = remaining & -remaining
        remaining ^= v
        if outside(span ^ v) == required:
            span ^= v
    return span


def run(sides, seqs, samples, stats):
    lengths = [side[2](seq) for side, seq in zip(sides, seqs)]
    best = min(range(2), key=lengths.__getitem__)
    k = lengths[best]

    def solve(j):
        sample = samples[j]
        if j:
            assert not sample & ~samples[j-1]
            assert k >= 2**(j-1)
        stats['depth', j] += 1
        A = 4**(j+1)
        cap = 2**j * (A+1)**2
        jumps = [side[3](seq, sample, cap) for side, seq in zip(sides, seqs)]
        reports = {i: trim(sides[i][1], g) for i, g in enumerate(jumps)
                   if g.bit_count() < cap}
        if len(reports) == 1 and next(iter(reports.values())).bit_count() + 1 <= 2**j:
            stats['one timeout, direct'] += 1
            if best not in reports:
                assert A*(next(iter(reports.values())).bit_count()+1) <= k+1
        elif len(reports) < 2:
            stats['one timeout, recurse' if reports else 'both timed out'] += 1
            reports = solve(j+1)
            for i, g in reports.items():
                errors = sample & sum(seqs[i]) & sides[i][1](g)
                stats['nonempty repair'] += bool(errors)
                reports[i] |= errors

        for i, g in reports.items():
            outside = sides[i][1]
            g = trim(outside, g)
            reports[i] = g
            eligible = sample & sum(seqs[i])
            assert not g & ~eligible
            assert outside(g) == outside(eligible)
            assert g.bit_count() <= lengths[i]

        if len(reports) == 2:
            small, large = sorted(reports, key=lambda i: reports[i].bit_count())
            if reports[large].bit_count()+1 > A*(reports[small].bit_count()+1):
                del reports[large]
                stats['ratio drop'] += 1
                if large == best:
                    stats['dropped shortest'] += 1
                    assert A*(reports[small].bit_count()+1) <= k+1
        return reports

    answers = solve(0)
    for i, g in answers.items():
        assert (sides[i][0][g] != bool(i)) == sides[0][0][sum(seqs[0])]
    stats['queries'] += 1


def check(edges, order, rng, stats, exhaustive=False):
    full = sum(order)
    f = [any(s & e == e for e in edges) for s in range(full+1)]
    dual = [not f[full ^ s] for s in range(full+1)]
    sides = option(f, order), option(dual, order)
    samples = [full]
    while samples[-1]:
        samples.append(samples[-1] & rng.randrange(full+1))
    for i in range(len(order)+1):
        seqs = order[:i], order[i:][::-1]
        if exhaustive:
            for side, seq in zip(sides, seqs):
                leave_one_out(side[1], sum(seq), stats)
        run(sides, seqs, samples, stats)


def threshold(n, cut, rank, tails, stats):
    # All rank-subsets are hyperedges. Closed forms avoid exponential tables
    # and allow forced deep samples at the full theoretical thresholds.
    full = (1 << n) - 1

    def side(q):
        class Values:
            def __getitem__(self, s):
                return s.bit_count() >= q

        def outside(s):
            return 0 if s.bit_count() >= q else full ^ s

        def scan(seq, sample, cap):
            chosen = 0
            for v in seq:
                if sample & v:
                    chosen |= v
                    if chosen.bit_count() >= min(q, cap):
                        break
            return chosen

        return Values(), outside, lambda seq: min(len(seq), q), scan

    order = tuple(1 << i for i in range(n))
    run((side(rank), side(n-rank+1)), (order[:cut], order[cut:][::-1]),
        [full] + tails, stats)


if __name__ == '__main__':
    rng = Random(713)
    stats = Counter()
    for mask in range(256):
        check([e for e in range(8) if mask >> e & 1], (1, 2, 4), rng, stats, True)
    for _ in range(500):
        n = rng.randrange(1, 11)
        order = tuple(1 << i for i in rng.sample(range(n), n))
        edges = rng.sample(range(1, 1 << n), rng.randrange(1, min(1 << n, 20)))
        check(edges, order, rng, stats)

    for cut in range(81):
        for _ in range(8):
            threshold(80, cut, 40, [rng.getrandbits(80)], stats)
    threshold(80, 30, 40, [(1 << 30)-1], stats)
    threshold(2400, 1200, 1200, [(1 << 2400)-1, 0], stats)
    assert all(stats[t] for t in (('depth', 2), 'one timeout, direct',
                                   'one timeout, recurse', 'both timed out',
                                   'nonempty repair', 'dropped shortest'))
    print(dict(stats))
