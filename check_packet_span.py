"""Packet word coding under arbitrary fragmentation, including reversed firsts."""
from collections import Counter
from random import Random


def trial(rng, order, components, counts):
    first = list(dict.fromkeys(order))
    spans = Counter()
    inv = Counter()
    for part in set(components):
        sub = [i for i, c in zip(order, components) if c == part]
        local = list(dict.fromkeys(sub))
        present = [i for i in first if i in local]
        code = {}
        gaps = {}
        for j, i in enumerate(present):
            code[i] = sum(local.index(x) < local.index(i) for x in present[j+1:])
            inv[i] += code[i]
            pos = [k for k, x in enumerate(sub) if x == i]
            spans[i] += pos[-1]-pos[0]+1
            gaps[i] = [y-x for x, y in zip(pos, pos[1:])]
        # Information apart from names is the bit mask of first occurrences,
        # one inversion count per name, and the gaps between occurrences.
        mask = [k for k, x in enumerate(sub) if k == sub.index(x)]
        names = []
        for i in reversed(present):
            names.insert(code[i], i)
        result = [None]*len(sub)
        for pos, i in zip(mask, names):
            result[pos] = i
            for gap in gaps[i]:
                pos += gap
                result[pos] = i
        assert result == sub
        counts['terminals'] += 1
    for i in first:
        s = len(order)-order[::-1].index(i)-order.index(i)
        assert inv[i] <= s and spans[i] <= s
        counts['inversions'] += inv[i]
    counts['trials'] += 1


if __name__ == '__main__':
    stats = Counter()
    rng = Random(904)
    for _ in range(2000):
        n = rng.randrange(2, 70)
        k, r = rng.randrange(1, n), rng.randrange(1, n)
        trial(rng, rng.choices(range(k), k=n), rng.choices(range(r), k=n), stats)
    print(dict(stats))
