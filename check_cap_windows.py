"""Recover last drops using only counts, then replay requests from the two ends."""
from collections import Counter
from random import Random
from check_record_caps import plane_stream


def assign(options, counts):
    # Bipartite matching against copies of reported minima, without prices.
    owners = {t: [] for t in counts}

    def augment(s, tried):
        for t in options[s]:
            if t not in owners or t in tried:
                continue
            tried.add(t)
            if len(owners[t]) < counts[t]:
                owners[t].append(s)
                return True
            for j, old in enumerate(owners[t]):
                if augment(old, tried):
                    owners[t][j] = s
                    return True
        return False

    for s in options:
        assert augment(s, set())
    return {s: t for t, group in owners.items() for s in group}


def check(z, rows, k):
    n = len(rows)
    adjacent = [[] for _ in z]
    drops = [[] for _ in z]
    cap = z.copy()
    for i, (ns, lo, u, w) in enumerate(rows):
        assert w in ns and lo <= z[w] <= u
        for s in ns:
            adjacent[s].append(i)
            if u < cap[s]:
                cap[s] = u
                drops[s].append(i)
    cutoff = [n]*len(z)
    for j in range(k):
        actual = {s: ds[-1-j] for s, ds in enumerate(drops) if len(ds) > j}
        # The only side information is the active mask and histogram.
        choices = {s: [i for i in adjacent[s] if i < cutoff[s]] for s in actual}
        decoded = assign(choices, Counter(actual.values()))
        assert actual == decoded
        cutoff = [decoded.get(s, -1) for s in range(len(z))]

    stats = Counter()
    past = [0]*len(z)
    cap = z.copy()
    for i, (ns, lo, u, w) in enumerate(rows):
        active = []
        for s in ns:
            assert (i > cutoff[s]) == (sum(t >= i for t in drops[s]) < k)
            if past[s] < k or i > cutoff[s]:
                active.append(s)
        if w in active:
            values = sorted({cap[s] for s in active}, reverse=True)
            skips = next(j for j, v in enumerate(values) if v <= u)
            assert lo <= values[skips] <= u
            stats['skips'] += skips
            stats['front' if past[w] < k else 'back_only'] += 1
        else:
            assert sum(t < i for t in drops[w]) >= k
            assert sum(t > i for t in drops[w]) >= k
            stats['middle'] += 1
        for s in ns:
            if u < cap[s]:
                past[s] += 1
                cap[s] = u
    assert stats['skips'] <= (2*k-1)*len(z)
    return stats


if __name__ == '__main__':
    rng, sums = Random(23), Counter()
    for _ in range(2500):
        n = rng.randint(4, 32)
        z = [rng.randint(1, 64) for _ in range(n)]
        rows = []
        for i in range(n):
            w = rng.randrange(n)
            ns = {s for s in range(n) if rng.randrange(2)} | {w}
            rows.append((ns, 1, rng.randint(z[w], 64), w))
        sums.update(check(z, rows, rng.randint(1, 3)))
    assert sums['back_only'] and sums['middle']
    print('random', sums)
    for q in (2, 3, 5, 7, 11, 17, 31):
        stats = check(*plane_stream(q), 1)
        assert stats['middle'] == 0 and stats['skips'] == 2*q*q
        print('plane', q, stats)
