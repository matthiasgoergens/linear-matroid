"""Exercise late rejections on perturbed pair tables against exact greedy."""
from random import Random

rng = Random(20261226)


def bit(i):
    return 1 << i


def block(i):
    return 3 << (2*i)


def union(indices):
    return sum(map(block, indices))


def greedy(rank, order, contraction=0):
    s, ans = contraction, 0
    for x in order:
        t = s | bit(x)
        if rank(t) > rank(s):
            ans |= bit(x)
        s = t
    return ans


def trial(rank, order, h, e):
    m = 4*h
    full = list(range(m))
    pos = {x: i for i, x in enumerate(order)}

    def grow(seed):
        H = union(seed)
        r = rank(H)
        for i in full:
            if rank(H | block(i)) == r+2:
                H |= block(i)
                r += 2
        assert H.bit_count() <= 2*(h+2*e)
        assert all(rank(H | block(i)) <= r+1 for i in full)
        return H

    cand = {}
    for offset in (0, 2*h):
        ref = grow(full[2*h-offset:3*h-offset])
        for i in full[offset:offset+2*h]:
            a, b = sorted((2*i, 2*i+1), key=pos.get)
            cand[i] = a if rank(ref | bit(a)) == rank(ref) else b

    ids = sorted(full, key=lambda i: pos[cand[i]])
    first, tail = ids[:h], ids[h:]
    W = sum(bit(cand[i]) | (bit(cand[i] ^ 1)
            if pos[cand[i] ^ 1] < pos[cand[i]] else 0) for i in first)
    actual = greedy(rank, order)
    errors = caught = 0
    for j in range(0, 3*h, h):
        indices = tail[j:j+h]
        J = union(indices)
        V = J | union(first)
        H = grow([i for i in full if not V & block(i)][:h])
        P = sum(bit(cand[i]) for i in indices)
        row = [x for x in order if J & bit(x)]
        up = greedy(rank, row, W)
        low = greedy(rank, row, W | H)
        assert not (low & ~up)
        assert not (P & actual & ~up)
        err = (P & up).bit_count()
        assert err <= ((P & low).bit_count() + rank(V)+rank(W | H)
                       - rank(V | H)-rank(W))
        assert err <= 14*e
        assert (up ^ (J ^ P)).bit_count() <= 32*e
        errors += (P & actual).bit_count()
        caught += (P & ~up).bit_count()
    return errors, caught


def examples():
    for h in (4, 16, 32):
        m = 4*h
        even = sum(bit(2*i) for i in range(m))
        full = bit(2*m)-1
        for weak in (True, False):
            for delta in (-1, 0, 1):
                def raw(s):
                    if weak:
                        return min(h+delta, (s & even).bit_count()) + min(
                            3*h-delta, (s & (full ^ even)).bit_count())
                    return min(s.bit_count(), m, h+delta+((s | s >> 1) & even).bit_count())
                for swap in (0, 1):
                    # One transposition changes rank by at most one on every set.
                    def rank(s):
                        if swap and bool(s & 1) != bool(s & 8):
                            s ^= 9
                        return raw(s)
                    e = abs(delta)+swap
                    for _ in range(6):
                        order = rng.sample(range(2*m), 2*m)
                        yield trial(rank, order, h, e)
                        yield trial(lambda s: s.bit_count()+rank(full ^ s)-m,
                                    order[::-1], h, e)


if __name__ == '__main__':
    runs = list(examples())
    assert max(x for x, _ in runs) > 0
    print(len(runs), 'orders and orientations, max false guesses',
          max(x for x, _ in runs), 'total exact certificates', sum(y for _, y in runs))
