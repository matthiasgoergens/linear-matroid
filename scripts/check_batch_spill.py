"""Exact error propagation under simultaneous contraction and deletion."""
from itertools import product

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, order):
    ground = set(order)
    g = scan(rank, set(), order)
    count = killed = restored = 0
    for states in product(range(3), repeat=len(order)):
        c = {x for x in order if states[x] == 1}
        d = {x for x in order if states[x] == 2}
        a = ground - c - d
        k = scan(rank, c, [x for x in order if x not in c])
        h = scan(rank, c, [x for x in order if x in a])
        assert k <= g and k - d <= h
        q = len((g & d) - k)
        u = len((g & h) - k)
        wrong = len(c - g) + len(g & d)
        spill = len((g & a) ^ h)
        assert spill + len(c) - rank(c) + rank(ground) - rank(ground-d) + 2*(q+u) == wrong
        count += 1
        killed += q > 0
        restored += u > 0
    return count, killed, restored


if __name__ == '__main__':
    rows = [check(binary(cols), list(range(4))) for cols in product(range(4), repeat=4)]
    rows.append(check(binary([1, 2, 4, 3, 5, 6, 7]), [3, 1, 5, 2, 6, 0, 4]))
    rows.append(check(vamos, [6, 1, 3, 7, 0, 2, 4, 5]))
    print('batches, positive q, positive u', *map(sum, zip(*rows)))
