"""Linear comparison path compression vs all legal last shortcuts."""
from itertools import permutations
from collections import Counter


def compress(pairs, cheaper, entries=None):
    """Return prefix costs and tiles since the last entry on the optimum.

    With entries, prefix costs are measured before a possible fresh entry
    at that boundary. None denotes an unreachable boundary.
    """
    exact, upto, pred = {}, {}, []
    costs = [0 if entries is None else None]
    restarted = set()

    def larger(i, j):
        return j if i is None or cheaper(pairs[i][0], pairs[j][0]) else i

    for j, (_, y) in enumerate(pairs):
        b = costs[-1]
        if entries is not None and j in entries and (b is None or entries[j] < b):
            b = entries[j]
            restarted.add(j)
        if b is None:
            pred.append(None)
            costs.append(None)
            continue
        exact[b] = larger(exact.get(b), j)
        upto[b] = larger(upto.get(b-1), exact[b])
        start = None
        while b in upto and cheaper(y, pairs[upto[b]][0]):
            start = upto[b]
            b -= 1
        costs.append(b+1)
        pred.append(start)
    tiles = []
    end = len(pairs)
    while end and costs[-1] is not None:
        i = pred[end-1]
        start = end-1 if i is None else i
        tiles.append((start, end-1, i is None))
        if start in restarted:
            break
        end = start
    return costs, tiles[::-1]


def check():
    counts = Counter()
    for n in range(5):
        for p in permutations(range(2*n)):
            pairs = list(zip(p[::2], p[1::2]))
            calls = 0

            def cheaper(x, y):
                nonlocal calls
                calls += 1
                return x < y

            costs, tiles = compress(pairs, cheaper)
            assert calls + costs[-1] <= 4*n
            slow = [0]
            for j, (_, y) in enumerate(pairs):
                slow.append(min([slow[-1]+1] +
                                [slow[i] for i in range(j+1) if y < pairs[i][0]]))
            assert costs == slow
            retained = []
            pos = 0
            for i, j, pay in tiles:
                assert i == pos
                pos = j+1
                if pay:
                    assert i == j
                    retained.append(i)
                    assert all(pairs[a][0] < pairs[j][1] for a in retained)
                else:
                    assert pairs[j][1] < pairs[i][0]
            assert pos == n and len(retained) == costs[-1]
            counts['orders'] += 1
            counts['saves_swaps'] += costs[-1] < sum(x < y for x, y in pairs)
    print(dict(counts))


if __name__ == '__main__':
    check()
