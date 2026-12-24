"""Check thresholds obtained by adding one row to a sampled transversal.

Keys are numbered in increasing weight order (arbitrary by relabelling).
Each target is an exclusive upper bound on acceptable key indices.
"""
from random import Random

from check_transversal_nomination import bits, greedy


def indices(mask):
    return (b.bit_length()-1 for b in bits(mask))


def incidence(n, rows):
    return [sum(1 << i for i, row in enumerate(rows) if row >> x & 1)
            for x in range(n)]


def matchable(columns, sample, labels):
    sub = [column if labels & (1 << x) else 0 for x, column in enumerate(columns)]
    return greedy(sub, sample) == labels


def canonical(columns, s, labels):
    """Pick a matching using only the enlarged row set and its basis."""
    assigned = {}
    for x in indices(labels):
        labels ^= 1 << x
        i = next(i for i in indices(s & columns[x])
                 if matchable(columns, s ^ (1 << i), labels))
        assigned[i] = x
        s ^= 1 << i
    return assigned


def check(n, rows, targets):
    m = len(rows)
    columns = incidence(n, rows)
    all_rows = (1 << m) - 1
    samples = range(1 << m)
    winners = [greedy(columns, s) for s in samples]
    cheap = [row & ((1 << t)-1) for row, t in zip(rows, targets)]
    nu = greedy(incidence(n, cheap), all_rows).bit_count()
    mates = [canonical(columns, s, f) for s, f in enumerate(winners)]
    outputs = []
    reroutes = 0
    for s, f in enumerate(winners):
        assert f.bit_count() <= s.bit_count()
        output = []
        for i in indices(all_rows ^ s):
            enlarged = s | (1 << i)
            g = winners[enlarged]
            delta = g ^ f
            assert not delta & f and delta.bit_count() <= 1
            price = next((x for x in range(n) if not f >> x & 1
                          and matchable(columns, enlarged, f | (1 << x))), n)
            assert delta == ((1 << price) if price < n else 0)
            if price < n:
                # All possible assignments of row i in matchings covering g.
                options = [x for x in indices(g & rows[i])
                           if matchable(columns, s, g ^ (1 << x))]
                assert mates[enlarged][i] in options and max(options) <= price
                reroutes += not (rows[i] >> price & 1)
            if price < targets[i]:
                output.append(i)
                assert cheap[i]
        assert len(output) >= nu - s.bit_count() - f.bit_count()
        outputs.append(output)

    for h in range(1 << n):
        exposed = {i for i, row in enumerate(cheap) if not row & ~h}
        # p = 1/4. Weight each mask by its probability times 4**m.
        bad = sum(3**(m-s.bit_count()) * sum(i in exposed for i in outputs[s])
                  for s in samples)
        nominated = sum(3**(m-s.bit_count()) *
                        sum((h >> mates[s | (1 << i)][i]) & 1 for i in outputs[s])
                        for s in samples)
        hit = sum(3**(m-s.bit_count()) * (f & h).bit_count()
                  for s, f in enumerate(winners))
        assert bad <= nominated <= 3*hit <= 3*h.bit_count()*4**m
    return reroutes


if __name__ == "__main__":
    # With a<b<c, after {a,b} the new key from adding {a,c} is b,
    # even though the cheapest unused key in the second row is c.
    assert check(3, [3, 5], [3, 2]) > 0
    rng = Random(803)
    total = 0
    for _ in range(500):
        n = rng.randrange(1, 8)
        rows = [rng.getrandbits(n) for _ in range(rng.randrange(1, 7))]
        targets = [rng.randrange(n+1) for _ in rows]
        total += check(n, rows, targets)
    print("500 systems, all samples and hidden sets, rerouted increments:", total)
