"""Compare high-first bucket evaluation of min/max/pass DAGs with exact prices."""
from collections import Counter
from itertools import permutations, product
from random import Random


def evaluate(inputs, gates):
    # Wire zero is permanent bottom. The other inputs can repeat a label.
    v = [0, *inputs]
    ties = set()
    for op, i, j in gates:
        a, b = v[i], v[j]
        if op == 'pass':
            if a == b and a:
                ties.add(a)
            v.append(a if a > b else 0)
        elif op == 'min':
            v.append(min(a, b))
        else:
            assert op == 'max'
            v.append(max(a, b))
    return v, ties


def check(inputs, gates, requested, counts):
    # Distinct labels are named by true rank. The sorted split simulates
    # median selection. All other decisions see only bucket identifiers.
    truth, _ = evaluate(inputs, gates)
    pairs = [(truth[i], truth[j]) for op, i, j in gates if op == 'pass']
    expected = [truth[i] for i in requested]
    finished = []  # highest first, including skipped nonsingletons
    pending = [sorted(set(inputs))]
    while pending:
        group = pending.pop()
        buckets = [[], group, *reversed(finished)]
        code = {x: i for i, bucket in enumerate(buckets) for x in bucket}
        v, ties = evaluate([code.get(x, 0) for x in inputs], gates)
        assert all(len(buckets[t]) == 1 for t in ties if t > 1)
        assert all(len(buckets[v[i]]) == 1 for i in requested if v[i] > 1)
        split = len(group) > 1 and (1 in ties or any(v[i] == 1 for i in requested))
        # Every split has a true witness, even if later tied gates in the
        # coarse evaluation do not represent their actual operands.
        witness = any(x in group for x in expected) or any(
            a in group and b in group for a, b in pairs)
        assert split == (len(group) > 1 and witness)
        if split:
            m = len(group) // 2
            pending.extend((group[:m], group[m:]))
            counts['splits'] += 1
        else:
            assert v == [code.get(x, 0) for x in truth]
            finished.append(group)
            counts['skipped'] += len(group) > 1
    assert [buckets[v[i]][0] if v[i] else 0 for i in requested] == expected


if __name__ == '__main__':
    counts = Counter()
    ops = ('min', 'max', 'pass')
    for inputs in permutations((1, 2, 3)):
        for first in product(ops, range(4), range(4)):
            for second in product(ops, range(5), range(5)):
                check(inputs, (first, second), [5], counts)
                counts['exhaustive'] += 1
    rng = Random(5159)
    for _ in range(5000):
        n = rng.randint(1, 18)
        inputs = list(range(1, n+1)) + rng.choices(range(1, n+1), k=rng.randrange(n+1))
        rng.shuffle(inputs)
        start = len(inputs) + 1
        end = start + rng.randint(1, 45)
        gates = [(rng.choice(ops), rng.randrange(i), rng.randrange(i))
                 for i in range(start, end)]
        check(inputs, gates, rng.sample(range(end), rng.randint(0, end)), counts)
        counts['random'] += 1
    print(dict(counts))
