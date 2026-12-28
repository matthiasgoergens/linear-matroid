"""Check rank certificates on each projected face and both sample roundings."""
from collections import Counter
from check_reservation_paths import families


def check():
    stats = Counter()
    masks = range(64)
    bits = [1 << i for i in range(6)]
    for bases in families():
        if not any(63 ^ b in bases for b in bases):
            continue
        stats['matroids'] += 1
        rank = [max((b & x).bit_count() for b in bases) for x in masks]
        counts = {tuple(int(bool(a & i)) + int(bool(b & i)) for i in bits)
                  for a in bases for b in bases}
        g = sum(i for i, v in zip(bits, max(counts)) if v == 2)
        faces = {}
        for s in masks:
            c = max(v for v in counts if all(i & s or j == 1 for i, j in zip(bits, v)))
            if c not in faces:
                tight = [x for x in masks if 2*rank[x] ==
                         sum(j for i, j in zip(bits, c) if x & i)]
                face = [b for b in bases if all((b & x).bit_count() == rank[x] for x in tight)]
                r = [max((b & x).bit_count() for b in face) for x in masks]
                arcs = [(i, j) for i in bits for j in bits if i > j and
                        all(not (x & j) or (x & i) for x in tight)]
                closed = [x for x in masks if all(not (x & i) or (x & j) for i, j in arcs)]
                for x in closed:
                    assert (x & g).bit_count() >= r[x]
                    stats['closed'] += 1
                faces[c] = r, arcs, closed
                stats['faces'] += 1
            r, arcs, closed = faces[c]
            w = sum(bool(s & i) and j == 1 for i, j in zip(bits, c))
            lo = sum({j for i, j in arcs if i & s})
            hi = (63 ^ s) ^ sum({i for i, j in arcs if j & s})
            for p in (lo, hi):
                q = p | sum(i for i in bits if i & s and r[p | i] > r[p])
                a = s.bit_count() + w
                assert q in closed and r[q] == r[p | s]
                assert 2*(2*r[q]-q.bit_count()) >= a
                assert 6-2*(q ^ g).bit_count() >= a
                stats['roundings'] += 1
                stats['bonus'] += w > 0
                stats['strict'] += 2*(2*r[q]-q.bit_count()) > a
    print(stats)


if __name__ == '__main__':
    check()
