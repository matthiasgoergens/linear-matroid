"""Direct binary greedies for the two-cut bound and the private-label test."""
from itertools import product
from random import Random


def greedy(columns, order, keep):
    pivots, wins = {}, set()
    for i in order:
        x = columns[i] & keep
        while x:
            if x.bit_length() not in pivots:
                pivots[x.bit_length()] = x
                wins.add(i)
                break
            x ^= pivots[x.bit_length()]
    return wins


def check(q, k, w, coeff, rng):
    bare = [1 << i for i in range(q)]
    rows = [sum(((x >> i) & 1) << j for j, x in enumerate(w)) for i in range(q)]
    private = []
    for i, c in enumerate(coeff):
        x = bare[i]
        for j in range(k):
            if c >> j & 1:
                x ^= w[j]
        private.append(x)
    cols = bare+w+private
    labels = list(range(2*q))
    special = labels[q:]+labels[:q]
    count = 0
    for order in (special, rng.sample(labels, len(labels)), rng.sample(labels, len(labels))):
        profiles = []
        for s in range(1 << q):
            free = [i for i in order if i >= q or s >> i & 1]
            first, extra, seen = [], [], set()
            for i in free:
                r = i if i < q else i-q-k if i >= q+k else None
                if r is not None and s >> r & 1 and r not in seen:
                    first.append(i)
                    seen.add(r)
                else:
                    extra.append(i)
            win = greedy(cols, free, s)
            size = s.bit_count()
            assert len(win) == size and len(win.intersection(extra)) <= k
            if order == special:
                for i in range(q-k):
                    later = [r for r in range(i+1, q) if s >> r & 1]
                    dep = i not in greedy(rows, later+[i], (1 << k)-1)
                    assert (i+q+k in win) == (bool(s >> i & 1) and dep)
            d = 0
            for j in range(len(free)+1):
                pre = set(free[:j])
                d = max(d, min(size, j, k+len(pre.intersection(first)))-len(pre & win))
            ideal = set([i for i in free if i in first or i in extra[:k]][:size])
            assert len(ideal-win) <= 2*d
            profiles.append((size, free, first, extra, ideal))
            count += 1

        # Shared cutoffs for the uniform law on all masks.
        def cut(index, target):
            return next(j for j in range(2*q+1)
                        if sum(len(set(order[:j]).intersection(row[index]))
                               for row in profiles) >= len(profiles)*target)
        a, b, c = cut(1, q/2), cut(2, max(0, q/2-k)), cut(3, k)
        for size, free, first, extra, ideal in profiles:
            def num(xs, j):
                return len(set(order[:j]).intersection(xs))
            pred = set(first).intersection(order[:max(a, b)]) | set(extra).intersection(order[:min(a, c)])
            error = max(abs(size-num(free, a)), abs(max(0, size-k)-num(first, b)),
                        abs(k-num(extra, c)))
            assert len(pred ^ ideal) <= 2*error
    return count


if __name__ == '__main__':
    rng = Random(1153)
    cases = 0
    for u, v, a, b in product(range(4), repeat=4):
        cases += check(4, 2, [4+u, 8+v], [a, b], rng)
    for _ in range(40):
        cases += check(8, 2, [64+rng.randrange(64), 128+rng.randrange(64)],
                       [rng.randrange(4) for _ in range(6)], rng)
    print(cases, 'projection scans passed')
