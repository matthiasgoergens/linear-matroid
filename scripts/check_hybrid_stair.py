"""Exhaust all restrictions obtained by fixing any subset of the optimum
and its complement. Include every individual sample and every pivot."""
from math import comb


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s-1) & mask


def shape(active):
    pairs = (active & (active >> 1) & EVEN).bit_count()
    return pairs, active.bit_count()-2*pairs


def phi(active):
    m, u = shape(active)
    return sum(max(0, m - (1 << j)*u - (4**j)) for j in range(m.bit_length()))


EVEN = sum(1 << (2*i) for i in range(16))


def check(levels):
    n = levels*2
    all_ids = (1 << n)-1
    optimum = all_ids & EVEN
    ranks = []
    for mask in range(1 << n):
        # Any prefix excess must be discarded; the largest suffices.
        drop = max([0] + [(mask & ((1 << (2*i))-1)).bit_count()-i
                          for i in range(1, levels+1)])
        ranks.append(mask.bit_count()-drop)
    samples = 0
    for active in subsets(all_ids):
        fixed = optimum & ~active
        m, u = shape(active)
        intact = active & (active >> 1) & EVEN
        pairs_hit = marked_count = loss = 0
        for s in subsets(active):
            samples += 1
            marked = 0
            for x in bits(active):
                cheaper = active & (x-1)
                weak = fixed | (cheaper & s)
                strong = fixed | cheaper | (active & ~s & ~x)
                if ranks[weak | x] == ranks[weak]:
                    assert not (x & optimum)
                    marked |= x
                if ranks[strong | x] > ranks[strong]:
                    assert x & optimum
                    marked |= x
            marked_count += marked.bit_count()
            pairs_hit += (intact & (marked | (marked >> 1))).bit_count()
            loss += phi(active)-phi(active ^ marked)
        count = 1 << active.bit_count()
        assert loss <= 38*m*count
        assert all(t*pairs_hit <= 6*m*count for t in range(m+1)
                   if t*t <= m and t*u <= m)
        if active == all_ids:
            assert marked_count == (4*m+2)*comb(2*m, m)-2*count
        for x in bits(active):
            lo = active & (x-1)
            hi = active ^ lo ^ x
            assert phi(active)-phi(lo)-phi(hi) <= 38*m
    return samples


if __name__ == '__main__':
    print('Checked', sum(check(m) for m in range(1, 7)), 'sample/minor combinations')
    for m in (16, 64, 256, 1024, 4096, 16384):
        marked = (4*m+2)*comb(2*m, m)/(4**m) - 2
        print(2*m, round(marked, 2), f'{100*marked/(2*m):.2f}%')
