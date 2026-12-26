"""Check all masks, including repeated draws, on all four-key plans."""
from itertools import product


def check(n=4, k=4):
    # Increasing labels are increasing weights. Only cheaper neighbours matter.
    count = 0
    for plan in product(*(range(-1, 1 << x) for x in range(n))):
        for word in product(range(n), repeat=k):
            present = sorted({x for x in word if plan[x] >= 0})
            masks = []
            for bits in range(1 << len(present)):
                mask = {x for j, x in enumerate(present) if bits >> j & 1}
                cover = sum(x in mask for x in word)
                v = 0
                for x in mask:
                    v |= plan[x]
                tests = [max((x for x in mask if plan[x] >> y & 1), default=-1)
                         for y in range(n)]
                assert v.bit_count() == sum(y < t for y, t in enumerate(tests))
                masks.append((cover, v.bit_count()))
                count += 1
            for d in (1, 2, 3):
                used = spoiled = 0
                for x in word:
                    if plan[x] < 0:
                        continue
                    fresh = plan[x] & ~used
                    if fresh.bit_count() < d:
                        spoiled += 1
                    else:
                        for _ in range(d):
                            used |= fresh & -fresh
                            fresh &= fresh - 1
                assert all(v >= d*(cover-spoiled) for cover, v in masks)
    return count


if __name__ == '__main__':
    print(check(), 'masked samples passed')
