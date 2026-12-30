"""Two exact trials, including mixed contractions and rare signals."""
from itertools import product, permutations
from check_batch_compression import greedy, insert
from check_release_screen import subsets


def trial(cols, order, rows, d, s):
    h = greedy(cols, order, d, rows | s) - rows
    fail = set()
    for y in set(order)-rows-d:
        basis = {}
        for x in d | h | rows.intersection(order[:order.index(y)]):
            insert(basis, cols[x])
        if insert(basis, cols[y]):
            fail.add(y)
    g = greedy(cols, order, d, set(order)) - rows
    return fail, g & fail


def check(cols, order):
    rows = {0, 1}
    v = set(order)-rows
    empty = frozenset()
    cases = 0
    table = {(d,s): trial(cols, order, rows, d, s)
             for d in subsets(v) for s in subsets(v-d)}
    for (d,s), (l,b) in table.items():
        for y in v:
            dear = v.intersection(order[order.index(y)+1:])
            if not d and y not in l:
                assert table[d,s | {y}][0] & dear == l & dear
            after = d & dear
            assert (y in b) == (y in table[after, s | (d-after)][1])
            cases += 1
    return cases


def signal(r):
    # Units e, a, f, y, z1,...,zr
    rows = set(range(4+r))
    cols = [1 << i for i in range(4+r)]

    def put(x):
        cols.append(x)
        return len(cols)-1

    y = put(8)
    u = put(6)
    v = put(14)
    g = [put(1 << (4+i)) for i in range(r)]
    x = put(16 ^ 4)
    h = [put(cols[z] ^ cols[t]) for z,t in zip(g, g[1:]+[0])]
    order = [y,1,u,v,g[0],2,x,0] + g[1:] + h[::-1] + list(range(3,4+r))
    copies = set(h+[u,v])
    for s in subsets([y,x]+g):
        l, _ = trial(cols, order, rows, set(), copies | s)
        assert l == (set() if s.intersection(g+[x]) else {g[0],x})
        for sy in [set(),{y}]:
            _, b = trial(cols, order, rows, l, copies | sy)
            assert (y in b) == (bool(l) and not sy)


if __name__ == '__main__':
    for r in range(1, 10):
        signal(r)
    print('rare signals through r=9 passed')
    print(sum(check([1,2,*extra], order) for extra in product(range(4),repeat=3)
              for order in permutations(range(5))), 'direction checks passed')
