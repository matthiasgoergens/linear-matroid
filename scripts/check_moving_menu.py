"""Exhaust all fresh outsider pivots, and test conflicts at every pair of states."""
from collections import Counter
from itertools import combinations
from check_half_release import matroids


def check(n, bits, bases, stats):
    stats['matroids'] += 1
    def key(b):
        return tuple(bool(i & b) for i in bits)
    g = max(bases, key=key)
    def dominates(a, b):
        return all((a % (i*2)).bit_count() >= (b % (i*2)).bit_count() for i in bits)
    radius = {a: max((b & ~a).bit_count() for b in bases if dominates(b, a)) for a in bases}
    assert all((g & ~a).bit_count() <= radius[a] for a in bases)
    for s in range(1 << n):
        opt = {a: max((b for b in bases if not (a ^ b) & ~s), key=key) for a in bases}
        slots = {}
        for u in set(opt.values()):
            slots[u] = {}
            for x in bits:
                if x & s:
                    continue
                partners = [y for y in bits if y & s and u ^ y ^ x in bases]
                slots[u][x] = ((0, min(partners, default=1 << n)-1) if u & x
                               else (max(partners, default=0), 1 << n))
        states = {}
        for a in bases:
            todo = [opt[a]]
            seen = set()
            while todo:
                u = todo.pop()
                if u in seen:
                    continue
                seen.add(u)
                assert dominates(u, a)
                assert (u & ~a).bit_count() <= radius[a]
                for x, (lo, hi) in slots[u].items():
                    if (a ^ u) & x or lo <= x <= hi:
                        continue
                    for y in bits:
                        if y & s and u ^ x ^ y in bases and bool(u & x) == (x > y):
                            v = opt[u ^ x ^ y]
                            assert dominates(v, u)
                            assert (a ^ v) & ~s == ((a ^ u) & ~s) | x
                            todo.append(v)
                            stats['pivots'] += 1
            states[a] = seen
        for a, b in combinations(bases, 2):
            for u in states[a]:
                for v in states[b]:
                    cnt = 0
                    for x, (l, h) in slots[u].items():
                        ll, hh = slots[v][x]
                        if max(l, ll) <= min(h, hh) or ((u ^ a) | (v ^ b)) & x:
                            continue
                        assert any(y & s and min(h, hh) < y <= max(l, ll) for y in bits)
                        cnt += 1
                    assert ((a ^ b) & s).bit_count() <= cnt+(a ^ u).bit_count()+(b ^ v).bit_count()
                    stats['pairs'] += 1
                    stats['positive'] += ((a ^ b) & s).bit_count() > (a ^ u).bit_count()+(b ^ v).bit_count()


if __name__ == '__main__':
    stats = Counter()
    for n in range(1, 6):
        bits = [1 << i for i in range(n)]
        for bases in matroids(n, bits):
            check(n, bits, bases, stats)
    print(stats)
