"""Check the hidden cut formula and the reordered exact scan."""
from itertools import permutations, product, combinations
from random import Random
from check_depth_scan import scan


def check(cols, order, cuts):
    n = len(cols)
    ends = [0, *cuts, n]
    blocks = [set(range(a, b)) for a, b in zip(ends, ends[1:])]
    prefix = [set(range(i)) for i in ends]

    def rank(labels):
        pivots = {}
        for j in labels:
            x = cols[j]
            while x and x.bit_length() in pivots:
                x ^= pivots[x.bit_length()]
            if x:
                pivots[x.bit_length()] = x
        return len(pivots)

    def greedy(a, d):
        base = a.copy()
        for x in order:
            if x in d and rank(base | {x}) > rank(base):
                base.add(x)
        return base - a

    G = greedy(set(), prefix[-1])

    def deficit(X):
        return rank(X) - len(X & G)

    k = [deficit(prefix[i] | (G & B)) for i, B in enumerate(blocks)]
    pred = []
    for i, B in enumerate(blocks):
        if len(B) <= 8:
            assert k[i] == min(deficit(prefix[i] | set(Y))
                               for j in range(len(B)+1) for Y in combinations(B, j))
        W = greedy(prefix[max(0, i-1)], prefix[min(i+2, len(blocks))]) & B
        assert len((G & B) - W) <= (k[i-1] if i else 0)
        assert len(W - G) <= (k[i+1] if i+1 < len(k) else 0)
        pred.append(W)

    layout = []
    for i in range(len(blocks)+1):
        if i < len(blocks):
            layout.extend(sorted(pred[i]))
        if i >= 1:
            layout.extend(sorted(blocks[i-1] - pred[i-1]))
        if i < len(blocks):
            assert set(layout) == prefix[i] | pred[i]
    assert sorted(layout) == list(range(n))
    depth = max(deficit(set(layout[:i])) for i in range(n+1))
    assert depth <= 4*max(k)
    log, fail = scan(n, lambda I: rank({layout[i] for i in I}),
                     lambda i: order.index(layout[i]), depth)
    assert not fail
    assert set(layout) - {layout[j] for j in log if j is not None} == G
    return max(map(deficit, prefix)), max(k), depth


if __name__ == '__main__':
    rng = Random(573)
    trials = [check(c, o, [1, 3]) for c in product(range(4), repeat=4)
              for o in permutations(range(4))]
    for _ in range(1200):
        n = rng.randrange(5, 30)
        trials.append(check([rng.randrange(256) for _ in range(n)],
                            rng.sample(range(n), n),
                            sorted(rng.sample(range(1, n), rng.randrange(2, min(10,n))))))
    print(len(trials), 'cases;', sum(h > 0 for _, h, _ in trials), 'positive widths')
    m = 40
    cols = [1 << i for i in range(m)]
    print('adjacent pairs:', check(cols + cols, list(reversed(range(2*m))), [m]))
