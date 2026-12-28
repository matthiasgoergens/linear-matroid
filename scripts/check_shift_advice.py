"""Direct sums of sign cubes with advice selecting a global Horn closure."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random


def horn(rng, count):
    atoms = [1 << i for i in range(2*count)]
    rules = [(sum(rng.sample(atoms, rng.choice((1, 2, 2, 3)))), rng.choice(atoms))
             for _ in range(rng.randint(count, 5*count))]
    rules += [(0, rng.choice(atoms)) for _ in range(rng.randrange(count//3+1))]

    @lru_cache(None)
    def close(state):
        while True:
            old = state
            for premise, conclusion in rules:
                if state & premise == premise:
                    state |= conclusion
            if state == old:
                return state

    return close


def scan(close, base, sequence, word):
    kept, hidden, queried = [], [], []
    state = base
    for i in sequence:
        known = close(state)
        if (3 << (2*i)) & known == 3 << (2*i):
            hidden.append(i)
            continue
        atom = word & (3 << (2*i))
        queried.append(atom)
        if not known & atom:
            kept.append(atom)
            state |= atom
    return kept, hidden, queried


def trial(rng, b, d, m, stats):
    count = b*d*m
    plans = [horn(rng, count), horn(rng, count)]
    sign_one = sum(2 << (2*i) for i in range(count))
    copies = []
    full = 0
    for i in range(b):
        # None denotes a reference copy. Otherwise j chooses a paired coordinate.
        j = rng.randrange(d) if rng.randrange(2) else None
        rows = []
        for t in range(d):
            ids = list(range((i*d+t)*m, (i*d+t+1)*m))
            rng.shuffle(ids)
            digit = rng.randrange(2)
            signs = [rng.randrange(2) if j == t else digit ^ (z % 2) for z in ids]
            row = sum(1 << (2*z+s) for z, s in zip(ids, signs))
            rows.append((ids, row))
            full |= row
        copies.append((j, rows))

    def advice(word):
        return (word & sign_one).bit_count() % 2

    chosen = advice(full)
    close = plans[chosen]
    stats['plan '+str(chosen)] += 1
    reference = 0
    legal = 0
    runs, hidden = [], []
    for j, rows in copies:
        cells = sum(row for _, row in rows)
        if j is not None:
            ids, row = rows[j]
            base = reference | (cells ^ row)
            report = scan(close, base, ids, full)
            hidden.extend(report[1])
            runs.append((base, ids, report))
            stats['paired scans'] += 1
            stats['queried redundant signs'] += len(report[2]) - len(report[0])
            continue

        # This reference copy is granted only after processing all its
        # coordinates. Other coordinates here are context for each scan.
        for ids, row in rows:
            base = reference | (cells ^ row)
            aux = sum(1 << (2*z + rng.randrange(2)) for z in ids)
            gains, _, _ = scan(close, base, ids, aux)
            for atom in gains:
                if atom & row:
                    assert not close(legal) & atom
                    legal |= atom
                    stats['concatenated gains'] += 1
        reference |= cells

    assert legal & ~reference == 0
    hidden_pairs = sum(3 << (2*i) for i in hidden)
    certificate = full & ~hidden_pairs
    # Both signs of every hidden pair follow, all at once.
    assert close(certificate) == close(full) == close(certificate | hidden_pairs)
    stats['multiple paired copies hiding signs'] += sum(bool(r[1]) for _, _, r in runs) >= 2
    for flips in product((0, 1), repeat=len(hidden)):
        other = full ^ sum((3*f) << (2*i) for f, i in zip(flips, hidden))
        assert close(other) == close(certificate)
        # This is a replay under the fixed plan. Actual advice may change.
        for base, ids, report in runs:
            assert scan(close, base, ids, other) == report
        stats['changed advice'] += advice(other) != chosen
        stats['sign completions'] += 1
    for plan in plans:
        plan.cache_clear()


if __name__ == '__main__':
    random = Random(326123)
    counts = Counter()
    for _ in range(3000):
        trial(random, random.randint(2, 4), random.randint(2, 3), random.randint(2, 3), counts)
    print(dict(counts))
