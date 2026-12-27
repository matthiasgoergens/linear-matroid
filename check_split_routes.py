"""Exhaust the fundamental-slot worst-case formula on small binary matrices.

Vectors are bit masks. The first q columns are the identity basis.
"""
from itertools import combinations, permutations, product


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def match(A, selected):
    def extend(todo, used):
        if not todo:
            return True
        opts = A[todo[0]] & ~used
        while opts:
            bit = opts & -opts
            if extend(todo[1:], used | bit):
                return True
            opts ^= bit
        return False
    return extend(selected, 0)


def greedy(A, order, transversal):
    result = []
    for x in order:
        nxt = result + [x]
        if (match(A, nxt) if transversal else
                rank(A[i] for i in nxt) == len(nxt)):
            result.append(x)
    return set(result)


def witness(q, A, y):
    # A[y[i]] is the column matched to row i. Repeatedly peel a
    # source component, i.e. a minimal nonempty set with no incoming arc.
    slots = set(range(q))
    order = []
    loss = 0
    while slots:
        for size in range(1, len(slots) + 1):
            blocks = (set(d) for d in combinations(sorted(slots), size))
            D = next((d for d in blocks if all(
                not A[y[i]] & (1 << j) for i in d for j in slots - d)), None)
            if D:
                break
        mask = sum(1 << i for i in D)
        loss += len(D) - rank(A[y[i]] & mask for i in D)
        order.extend(y[i] for i in sorted(D))
        order.extend(sorted(D - set(y)))
        slots -= D
    order.extend(sorted(set(range(len(A))) - set(order)))
    assert sorted(order) == list(range(len(A)))
    assert greedy(A, order, True) == set(y)
    assert len(greedy(A, order, False) - set(y)) == loss
    return loss


def check(q, cols, all_orders):
    A = tuple(1 << i for i in range(q)) + cols
    losses = {}
    count = 0
    for y in permutations(range(len(A)), q):
        if all(A[x] & (1 << i) for i, x in enumerate(y)):
            loss = witness(q, A, y)
            key = frozenset(y)
            assert losses.setdefault(key, loss) == loss
            count += 1
    if all_orders:
        actual = {}
        for order in permutations(range(len(A))):
            Y = frozenset(greedy(A, order, True))
            G = greedy(A, order, False)
            actual[Y] = max(actual.get(Y, 0), len(G - Y))
        assert actual == losses
    return count


if __name__ == '__main__':
    for q, m, exhaustive in [(2, 3, True), (3, 2, True), (3, 3, False)]:
        total = sum(check(q, cols, exhaustive)
                    for cols in product(range(1 << q), repeat=m))
        print(q, m, 'matrices', 2**(q*m), 'matchings', total,
              'all orders' if exhaustive else 'constructed orders')
