"""Binary elimination checks for SHIFT_LOAD.md. No distributional assumptions."""
from itertools import product
from check_shift_pairs import dot


def coordinates(cols):
    pivots = {}
    for j, col in enumerate(cols):
        word = 1 << j
        while col:
            h = col.bit_length() - 1
            if h not in pivots:
                pivots[h] = col, word
                break
            a, b = pivots[h]
            col ^= a
            word ^= b
        assert col, "dependent"

    def expand(column):
        out = 0
        while column:
            v, w = pivots[column.bit_length()-1]
            column ^= v
            out ^= w
        return out
    return expand


def mix(cols):
    assert len(cols) % 2 == 0
    mask = 0
    for x in cols:
        mask ^= x
    return [mask ^ x for x in cols]


def check(h, k, layers):
    g = list(product(range(3), repeat=h))
    labels = list(product(g, range(2)))
    m = len(labels)
    width = m*k
    rank = (layers+1)*width + 2*layers*m
    units = [1 << j for j in range(rank)]
    w = [units[i*width:(i+1)*width] for i in range(layers+1)]
    sel, y, mates = [], [], []

    def char(s, b, keys):
        return sum(keys[2*j+c] for j, u in enumerate(g) for c in range(2)
                   if (1, 2, 3)[(dot(s, u)+b) % 3] & (1 << c))

    for i in range(1, layers+1):
        offset = (layers+1)*width + 2*(i-1)*m
        z = units[offset:offset+m]
        p = units[offset+m:offset+2*m]
        left = mix(w[0]) if i == 1 else w[i-1]
        y.append([x ^ z[j//k] for j, x in enumerate(left)])
        sums = [sum(w[i][j*k:(j+1)*k]) for j in range(m)]
        mates.extend(mix(p))
        sel.append([[char(s, b, z) ^ char(s, b+a, sums) ^ (p[j] if a == 2 else 0)
                     for j, (s, b) in enumerate(labels)] for a in range(3)])
    tail = mix(w[-1])
    first = sum(w, []) + mates + sum((row[0] for row in sel), [])
    second = sum(y, []) + tail + sum((row[1]+row[2] for row in sel), [])
    assert len(first) == len(second) == rank
    assert len(set(first+second)) == 2*rank and 0 not in first+second
    coordinates(second)
    transform = coordinates(first)
    support = [transform(x) for x in second]
    rows = [sum(1 << j for j, mask in enumerate(support) if mask >> i & 1)
            for i in range(rank)]
    assert min(map(int.bit_count, rows)) >= 2 and len(set(rows)) == rank
    seen = 1
    while True:
        old = seen
        for mask in support:
            if mask & seen:
                seen |= mask
        if old == seen:
            break
    assert seen.bit_count() == rank
    for shifts in product(g, repeat=layers):
        early = mates + [sel[i][-dot(s, shift) % 3][j] for i, shift in enumerate(shifts)
                         for j, (s, b) in enumerate(labels)]
        expand = coordinates(sum(w, []) + early)
        for i, shift in enumerate(shifts):
            for j, (u, b) in enumerate(labels):
                target = tuple((a+c) % 3 for a, c in zip(u, shift))
                idx = labels.index((target, b))
                for a in range(k):
                    before = 1 << (i*width+j*k+a)
                    if i == 0:
                        before ^= (1 << width)-1
                    packet = ((1 << k)-1) << ((i+1)*width+idx*k)
                    actual = expand(y[i][j*k+a]) & ((1 << ((layers+1)*width))-1)
                    assert actual == (packet | before)
    print(f"h={h} k={k} layers={layers} labels={2*rank} shifts={len(g)**layers}")


if __name__ == "__main__":
    for args in [(1, 2, 1), (1, 3, 3), (2, 2, 2), (2, 5, 2), (3, 3, 1)]:
        check(*args)
