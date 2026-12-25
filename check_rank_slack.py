"""Check the rank-slack price bounds for binary matroids on ordered trees.

Each input column is a bit vector. Its index is its strict cost rank.
A tree leaf is an index and an internal vertex a tuple of children.
"""
from bisect import bisect_left
from collections import Counter
from random import Random


def eliminate(columns, labels):
    """Greedy basis and outsider supports, by elimination over GF(2)."""
    pivots = {}
    winners = set()
    supports = {}
    for x in sorted(labels):
        vec, support = columns[x], set()
        while vec:
            i = vec.bit_length()
            if i not in pivots:
                pivots[i] = vec, support | {x}
                winners.add(x)
                break
            v, s = pivots[i]
            vec ^= v
            support ^= s
        else:
            supports[x] = support
    return winners, supports


def binary_rank(vectors):
    """Rank only, pivoting on low bits independently of eliminate()."""
    pivots = {}
    for v in vectors:
        while v:
            bit = v & -v
            if bit not in pivots:
                pivots[bit] = v
                break
            v ^= pivots[bit]
    return len(pivots)


def check_closure(columns, winners, supports, time):
    """Check both sides of every first closure using full ground-set prefixes."""
    assert winners.isdisjoint(supports)
    assert winners | supports.keys() == set(range(len(columns)))
    assert binary_rank(columns) == len(winners) == binary_rank(columns[x] for x in winners)
    for x, support in supports.items():
        # Uniqueness follows from independence of the winners. A bad support
        # can have the right maximum even when cancellation was forgotten.
        assert support <= winners and all(b < x for b in support)
        residual = columns[x]
        for b in support:
            residual ^= columns[b]
        assert residual == 0

    ranks = [binary_rank(columns[:i]) for i in range(len(columns)+1)]
    assert winners == {i for i in range(len(columns)) if ranks[i+1] > ranks[i]}
    for x, t in time.items():
        assert -1 <= t <= x
        assert binary_rank(columns[:t+1] + [columns[x]]) == ranks[t+1]
        if t >= 0:
            assert binary_rank(columns[:t] + [columns[x]]) > ranks[t]


def lds(values):
    """Longest strictly decreasing subsequence."""
    tails = []
    for v in values:
        i = bisect_left(tails, -v)
        tails[i:i+1] = [-v]
    return len(tails)


def check(columns, tree, k):
    winners, supports = eliminate(columns, range(len(columns)))
    parent, children, labels, rank = {}, {}, {}, {}

    def visit(t):
        if isinstance(t, int):
            node = (t,)
            parts = []
        else:
            parts = [visit(child) for child in t]
            node = sum(parts, ())
            for part in parts:
                parent[part] = node
        children[node] = parts
        labels[node] = set(node)
        rank[node] = binary_rank(columns[x] for x in node)
        return node

    root = visit(tree)
    assert len(root) == len(labels[root]) and labels[root] <= set(range(len(columns)))
    cover, price = {}, {}
    for y, support in supports.items():
        if y not in labels[root] or not support <= labels[root]:
            continue
        node = (y,)
        while not support <= labels[node]:
            node = parent[node]
        if rank[node] <= len(support) + k:
            cover[y] = node
            price[y] = max(support, default=-1)
            assert sum(b > price[y] for b in winners & labels[node]) <= k

    # All labels have a closure time, including outsiders whose circuit
    # uses winners outside the public tree. Test individual routed edges.
    time = {x: x if x in winners else max(supports[x], default=-1)
            for x in range(len(columns))}
    check_closure(columns, winners, supports, time)
    assert all(price[y] == time[y] for y in cover)

    def cut(node):
        times = sorted({time[x] for x in node}, reverse=True)
        return times[k] if len(times) > k else -1

    stats = Counter(instances=1, designated=len(cover))
    for node in labels:
        exports = [y for y in node if y in cover and labels[node] <= labels[cover[y]]]
        targets = {cover[y] for y in exports}
        prices = {price[y] for y in exports}
        assert all(cut(cover[y]) <= price[y] for y in exports)
        assert len(targets) <= k+1 and len(prices) <= k+1
        stats['multiple targets'] += len(targets) > 1
        stats['multiple prices'] += len(prices) > 1

    def scale(node):
        return len(node).bit_length() - 1

    for top in labels:
        if len(top) == 1 or top in parent and scale(parent[top]) == scale(top):
            continue
        path = [top]
        while True:
            same = [v for v in children[path[-1]] if scale(v) == scale(top)]
            if not same:
                break
            assert len(same) == 1
            path.extend(same)
        outsiders, insiders, both = [], [], []
        for node in reversed(path):
            best = sorted(winners & labels[node], reverse=True)
            cutoff = best[k] if len(best) > k else -1
            q = cut(node)
            for child in children[node]:
                if child in path:
                    continue
                for x in child:
                    if x in winners:
                        both.append(max(x, q))
                    elif time[x] >= q:
                        both.append(time[x])
                        stats['local forecasts'] += 1
                    if cover.get(x) in path:
                        outsiders.append(price[x])
                    if x in winners:
                        insiders.append(max(x, cutoff))
        for name, values in [('outsider', outsiders), ('winner', insiders), ('combined', both)]:
            length = lds(values)
            assert length <= k+1
            stats[name + ' tight nonconstant'] += length == k+1 > 1
    return stats


def random_tree(rng, leaves):
    if len(leaves) == 1:
        return leaves[0]
    if rng.randrange(2):
        cuts = [1]  # mix in long combs
    else:
        cuts = sorted(rng.sample(range(1, len(leaves)), rng.randint(1, min(5, len(leaves)-1))))
    return tuple(random_tree(rng, leaves[a:b]) for a, b in zip([0]+cuts, cuts+[len(leaves)]))


if __name__ == '__main__':
    rng = Random(671854)
    total = Counter()
    # Winners 11 and 10. Vector 01 needs both (time 1, not 0). For the
    # second 10 the two occurrences of 11 must cancel, leaving only 10.
    total.update(check([3, 2, 1, 2, 0], (0, 1, 2, 3, 4), 1))
    for _ in range(2000):
        n = rng.randint(4, 52)
        dim = rng.randint(1, n)
        columns = []
        for i in range(n):
            v = rng.getrandbits(dim)
            if i and rng.randrange(3) == 0:
                v = rng.choice(columns)
            columns.append(v)
        leaves = rng.sample(range(n), rng.randint(n//2, n))
        total.update(check(columns, random_tree(rng, leaves), rng.randrange(5)))

    # Parallel pairs with all winners and all outsiders in opposite branches.
    # Both sequences attain k+1, including for k larger than in the random run.
    for k in range(1, 10):
        r = k+1
        columns = [1 << i for i in range(r)] * 2
        tree = (tuple(reversed(range(r))), tuple(reversed(range(r, 2*r))))
        stats = check(columns, tree, k)
        assert stats['outsider tight nonconstant'] and stats['winner tight nonconstant']
        total.update(stats)
    assert total['multiple targets'] and total['multiple prices']
    print(dict(total))
