"""Check grouped dual-rank filtering against greedy on small binary matroids.

Integers represent GF(2) columns. Key numbers give true ranks. Graph and
set-maximum batches are simulated directly, so this checks correctness
and sampling identities, not comparison counts.
"""
from random import Random


def greedy(columns, items):
    pivots = {}
    taken = set()
    for i in sorted(items):
        v = columns[i]
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                taken.add(i)
                break
            v ^= pivots[j]
    return taken


def span_query(x, ys, rho, rng):
    def visit(available, fixed):
        live = {y for y in available if rho(fixed | {y}) > rho(fixed)}
        if not live or max(live) <= x:
            return fixed
        pivot = max(live)
        sample = {y for y in available if rng.randrange(2)}
        found = visit(sample, fixed | {pivot})
        return found | {y for y in available if y > x
                        and rho(found | {y}) > rho(found)}

    result = visit(ys, set())
    assert result <= {y for y in ys if y > x}
    assert rho(result) == rho({y for y in ys if y > x})
    return result


def check(columns, n, rng):
    full = greedy(columns, columns)
    buckets = [{e for e in columns if e[0] == x} for x in range(n)]
    kept_total = 0
    sample_total = 0
    for mask in range(1 << n):
        sample = {x for x in range(n) if mask >> x & 1}
        sampled = {e for e in columns if e[0] in sample}
        basis = greedy(columns, sampled)
        keep = set(basis)
        sample_total += len(basis)
        for x in set(range(n)) - sample:
            block = buckets[x]

            def rest(h):
                return {e for e in basis if e[0] not in h}

            def gain(h):
                return len(greedy(columns, rest(h) | block)) - len(rest(h))

            witness = span_query(x, sample, gain, rng)
            # The fixed basis prefix is contracted before processing x.
            chosen = greedy({(0, *e): columns[e] for e in rest(witness)}
                            | {(1, *e): columns[e] for e in block},
                            [(0, *e) for e in rest(witness)]
                            + [(1, *e) for e in block])
            extra = {e[1:] for e in chosen if e[0]}
            assert extra == greedy(columns, sampled | block) & block
            keep |= extra
        assert greedy(columns, keep) == full
        kept_total += len(keep)
    assert kept_total == 2 * sample_total


if __name__ == '__main__':
    rng = Random(781)
    tested = 0
    for _ in range(300):
        n = rng.randint(1, 7)
        dim = rng.randint(1, 15)
        data = {(x, i): rng.randrange(1 << dim)
                for x in range(n) for i in range(rng.randrange(8))}
        check(data, n, rng)
        tested += 1 << n
    print(f"Checked {tested} samples on 300 labelled binary matroids")
