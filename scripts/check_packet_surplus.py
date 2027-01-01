"""All masks on overlapping predecessor packets, with and without earlier targets."""
from itertools import permutations
from random import Random


def check(r, order, d, req):
    def packet(x):
        return (1 << x) | req[x]

    def raises(a, x):
        return r[a | (1 << x)] > r[a]

    def greedy(l):
        a = b = 0
        for x in l:
            if raises(a, x):
                b |= 1 << x
            a |= 1 << x
        return b

    t = [x for x in order if d >> x & 1]
    g = greedy(order)
    ideal = 0
    for x in order:
        assert not req[x] & ~ideal
        ideal |= 1 << x
    bound = 0
    for l in permutations(t):
        a = cnt = 0
        for x in l:
            cnt += raises(a | req[x], x)
            a |= packet(x)
        bound = max(bound, cnt)
    kept = paid = 0
    for mask in range(1 << len(t)):
        s = [x for i, x in enumerate(t) if mask >> i & 1]
        # First suppliers only. Within each supplied packet break ties publicly.
        seen, packed = 0, []
        for x in s:
            packed.extend(i for i in range(len(order)) if req[x] & ~seen & (1 << i))
            if not seen >> x & 1:
                packed.append(x)
            seen |= packet(x)
        f = greedy(packed)
        a = survivors = 0
        for x in t:
            bit = raises(a | req[x], x)
            assert bit == raises((a & f) | req[x], x)
            assert bit or not g >> x & 1
            kept += bit
            if x in s:
                survivors += bit
                a |= packet(x)
        assert survivors <= bound
        paid += survivors
    assert kept == 2 * paid
    return 1 << len(t)


if __name__ == '__main__':
    rnd = Random(971)
    v = [min(4, x.bit_count()) - int(x in (15, 51, 195, 60, 204)) for x in range(256)]
    total = 0
    for trial in range(300):
        order = rnd.sample(range(8), 8)
        d = sum(1 << x for x in rnd.sample(range(8), 5))
        req = [0] * 8
        prior = 0
        for x in order:
            req[x] = prior & rnd.randrange(256)
            prior |= 1 << x
        if trial % 3 == 0:
            r = v
        else:
            cols = [rnd.randrange(16) for _ in order]
            r = []
            for mask in range(256):
                span = {0}
                for i, c in enumerate(cols):
                    if mask >> i & 1:
                        span |= {x ^ c for x in span}
                r.append(len(span).bit_length() - 1)
        total += check(r, order, d, req)
    print(total, 'masks, all passed')
