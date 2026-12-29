"""Check one switch per label through stable hypercube prefix refinements."""
from itertools import permutations, product
from random import Random


def insert(basis, v):
    while v:
        i = v.bit_length()-1
        if i not in basis:
            basis[i] = v
            return True
        v ^= basis[i]
    return False


def valid(columns, order):
    for k in range(1, len(order)+1):
        basis = {}
        if not all(insert(basis, columns[i] & ((1 << k)-1)) for i in order[:k]):
            return False
    return True


def matrix(d, rng):
    # Fix a matrix per dimension before testing any fresh orders.
    if d < 2:
        return tuple(range(1, d+1)), [tuple(range(d))]
    choices = []
    for _ in range(20):
        columns = tuple(rng.sample(range(1, 1 << d), d))
        orders = [p for p in permutations(range(d)) if valid(columns, p)]
        if len(orders) > len(choices):
            best, choices = columns, orders
    assert choices
    return best, choices


def audit(L, matrices, rng):
    edges = {(x, i): x*L+i for x in range(1 << L) for i in range(L)
             if not x & (1 << (L-1-i))}
    packets = []
    for x in reversed(range(1 << L)):
        for up in (True, False):
            bits = [i for i in range(L) if ((x, i) in edges) == up]
            if not up:
                bits.reverse()
            rows = [edges[x if up else x ^ (1 << (L-1-i)), i] for i in bits]
            columns, orders = matrices[len(rows)]
            vectors = [sum(1 << r for j, r in enumerate(rows) if v >> j & 1)
                       for v in columns]
            packets.append((x, up, bits, vectors, orders))

    options = [p[-1] for p in packets]
    orders = (product(*options) if L <= 3 else
              (tuple(rng.choice(P) for P in options) for _ in range(150)))
    trials = 0
    for trial in orders:
        trials += 1
        switches = [[0]*len(p) for p in trial]
        previous = set()
        for j in range(L+1):
            basis, chosen = {}, set()
            # Stable sort preserves decreasing vertex order and U before D.
            for a in sorted(range(len(packets)), key=lambda a: packets[a][0] >> (L-j)):
                x, up, bits, vectors, _ = packets[a]
                length = sum(i < j if up else i >= j for i in bits)
                for position, c in enumerate(trial[a]):
                    won = insert(basis, vectors[c])
                    assert won == (position < length), (L, j, x, up, position)
                    if won:
                        chosen.add((a, c))
            assert len(chosen) == len(edges)
            if j:
                for a, c in previous ^ chosen:
                    switches[a][c] += 1
            previous = chosen
        assert all(k == 1 for packet in switches for k in packet)
    print(f"L={L}, {2*len(edges)} labels, {trials} orders passed.")


def basis_keys(vectors, order):
    basis = {}
    return {key for key in order if insert(basis, vectors[key])}


def three_packets(rng):
    for trial in range(1500):
        n = rng.randrange(1, 40)
        rank = rng.randrange(n+1)
        U = list(range(n))
        vectors = {x: rng.getrandbits(rank) for x in U}
        B = basis_keys(vectors, U)
        S, P = [], []
        for x in U:
            if x in B:
                vectors[x+n] = vectors[x]
                P.append(x+n)
            else:
                vectors[x+n] = 1 << (n+x)
                vectors[x] ^= vectors[x+n]
                S.append(x+n)
        rng.shuffle(U)
        original = {x: vectors[x] % (1 << n) for x in U}
        assert basis_keys(vectors, P+S+U) == set(P+S)
        assert basis_keys(vectors, S+U+P) == set(S) | basis_keys(original, U)
        assert basis_keys(vectors, U+S+P) == set(U)
    print("Three-packet reduction passed 1500 binary instances.")


def arbitrary_tree(L, t, rng):
    rows = [[] for _ in range(2 << L)]
    count = 0
    cube = set()
    for x in range(1 << L):
        for y in [x] + [x | (1 << i) for i in range(L) if not (x >> i) & 1]:
            if x != y:
                cube.add((2*x, 2*y+1))
            for packet in (2*x, 2*y+1):
                rows[packet].extend(range(count, count+t))
            count += t
    cols, keys = [], []
    for row in rows:
        pivots = {}
        packet = []
        while len(packet) < len(row):
            col = sum(rng.randrange(2) << i for i in row)
            if insert(pivots, col):
                packet.append(len(cols))
                cols.append(col)
        rng.shuffle(packet)
        keys.append(packet)
    switches = [0]*len(cols)

    def visit(lo, hi, earlier):
        order = [x for p in reversed(range(lo, hi)) for x in keys[p]]
        answer = basis_keys(cols, earlier+order) & set(order)
        if hi-lo == 1:
            assert len(answer) == (0 if lo % 2 else len(order))
            return answer
        mid = rng.randrange(lo+1, hi)
        left = visit(lo, mid, earlier)
        right = visit(mid, hi, earlier+[x for p in range(lo, mid) for x in keys[p]])
        for x in answer ^ (left | right):
            switches[x] += 1
        charged = set()
        c = mid//2
        for u, v in list(cube):
            if lo <= u < mid <= v < hi:
                x, y = u//2, v//2
                bit = (x ^ y).bit_length()-1
                packet = u if ((x ^ c) >> bit) & 1 else v
                assert ((packet//2) ^ c).bit_length()-1 == bit
                assert packet not in charged
                charged.add(packet)
                cube.remove((u, v))
        return answer

    root = visit(0, len(keys), [])
    assert root == {x for packet in keys[1::2] for x in packet}
    assert not cube
    assert all(k == 1 for k in switches)


if __name__ == '__main__':
    rng = Random(825)
    matrices = [matrix(d, rng) for d in range(7)]
    print("Valid permutations per fixed matrix:", [len(P) for _, P in matrices])
    for L in range(1, 7):
        audit(L, matrices, rng)
    three_packets(rng)
    for _ in range(200):
        arbitrary_tree(rng.randrange(1, 6), rng.randrange(1, 6), rng)
    print("Arbitrary trees with private bundles passed 200 instances.")
