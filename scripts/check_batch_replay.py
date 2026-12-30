"""Binary rare-message family and exact forced-inclusion replay."""
from itertools import permutations, product
from check_batch_compression import greedy, insert
from check_release_screen import subsets


def chain(k):
    # Coordinate zero is e, the other units are the winners.
    rows = list(range(k+1))
    cols = [1 << i for i in rows]
    targets = list(range(k+1, 2*k+1))
    cols.extend(cols[1:])
    backup = list(range(2*k+1, 3*k+1))
    cols.extend(cols[j] ^ cols[j+1 if j < k else 0] for j in range(1, k+1))
    order = targets[:1] + [0] + targets[1:] + backup[::-1] + rows[1:]
    assert greedy(cols, order, set(), set(order)) == set(targets+[0])
    for s in subsets(targets):
        h = greedy(cols, order, set(), set(rows+backup) | s) - set(rows)
        batch = set()
        for y in targets+backup:
            span = {}
            for x in h | set(rows).intersection(order[:order.index(y)]):
                insert(span, cols[x])
            if insert(span, cols[y]):
                batch.add(y)
        assert batch == (set() if s else {targets[0]})


def replay(cols, order):
    v = set(order)-{0, 1}
    g = greedy(cols, order, set(), set(order)) & v
    count = 0
    for d in subsets(g):
        for s in subsets(v-d):
            a = s | {0, 1}
            assert greedy(cols, order, d, a) | d == greedy(cols, order, set(), a | d)
            count += 1
    return count


if __name__ == '__main__':
    for k in range(1, 13):
        chain(k)
    print('8190 chain patterns passed')
    print(sum(replay([1, 2, *extra], order) for extra in product(range(4), repeat=3)
              for order in permutations(range(5))), 'forced-inclusion checks passed')
