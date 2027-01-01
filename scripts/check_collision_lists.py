"""Exhaust the fresh sample at each reached state. Exercise nonunit lists."""
from collections import Counter
from random import Random


def pilot(rows, active, d, gone):
    # Prefix augmentations give the greedy label set, not serial row choices.
    slots = [i for i in active for _ in range(d[i])]
    matching = {}

    def add(x, seen):
        for j, i in enumerate(slots):
            if j in seen or x not in rows[i]:
                continue
            seen.add(j)
            if j not in matching or add(matching[j], seen):
                matching[j] = x
                return True
        return False

    return {x for x in sorted(set().union(*(rows[i] for i in active)) - gone)
            if add(x, set())}


def first(row, removed, k):
    return sorted(row - removed)[:k]


def run(rng, compressed):
    m = 6
    labels = range(17)
    hidden = set(rng.sample(range(9), 4))
    d = [rng.randint(1, 3) for _ in range(m)]
    rows = [{x for x in labels if rng.random() < .35} for _ in range(m)]
    for i, row in enumerate(rows):
        row.update(range(17+3*i, 20+3*i))  # late private padding
    clean = [first(row, hidden, k) for row, k in zip(rows, d)]
    b = rng.randint(1, 2)
    good, load = set(), Counter()
    for i, items in enumerate(clean):
        if all(load[x] < b for x in items):
            good.add(i)
            load.update(items)
    active, gone, saved = set(range(m)), set(), {}
    checks = 0
    damaged = set(range(m)) - good
    for round_id in range(4):
        if not active:
            break
        classes = {}
        for x in set().union(*rows) - gone:
            trace = tuple(i for i in active if x in rows[i])
            if trace:
                classes.setdefault(trace, set()).add(x)
        cap = max(d) if compressed else 100
        view = set().union(*(set(sorted(c)[:cap]) for c in classes.values()))
        current = [r & view for r in rows]

        def affected(f):
            touched = set().union(*(c for c in classes.values() if c & f))
            hurt = {i for i in active - damaged if touched.intersection(clean[i])}
            assert len(hurt) <= b*len(f)
            return touched, damaged | hurt

        paid = leaks = 0
        for mask in range(1 << len(active)):
            sample = [i for j, i in enumerate(sorted(active)) if mask >> j & 1]
            f = pilot(current, sample, d, gone)
            removed = gone | f
            lists = {i: first(current[i], removed, d[i]) for i in active}
            _, hurt = affected(f)
            dirty = {i for i in active - hurt if hidden.intersection(lists[i])}
            freq = Counter(x for a in (saved | lists).values() for x in a)
            stay = {i for i in active if any(freq[x] > 2*b for x in lists[i])}
            assert len(stay) <= len(dirty) + (1 + 2*max(d))*len(hurt)
            paid += len(f & hidden)
            leaks += len(dirty)
            checks += 1
        assert leaks <= 2*paid
        sample = [i for i in active if rng.random() < 2**(round_id-4)]
        f = pilot(current, sample, d, gone)
        touched, damaged = affected(f)
        gone |= touched
        lists = {i: first(current[i], f, d[i]) for i in active}
        freq = Counter(x for a in (saved | lists).values() for x in a)
        for i, a in lists.items():
            if all(freq[x] <= 2*b for x in a):
                saved[i] = a
                active.remove(i)
        assert all(v <= 2*b for v in Counter(x for a in saved.values() for x in a).values())
        assert sum(a != clean[i] for i, a in saved.items()) <= len(damaged)+2*b*len(hidden)
    return checks, len(saved), 4-round_id


if __name__ == "__main__":
    rng = Random(171695)
    results = [run(rng, c) for c in (False, True) for _ in range(1000)]
    print(sum(x for x, _, _ in results), "sample transitions,",
          sum(z == 1 for _, _, z in results), "runs reaching round four")
