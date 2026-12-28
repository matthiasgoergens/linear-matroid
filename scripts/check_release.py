"""Exhaustive two-slot check of the random-release obstruction."""
from itertools import permutations, combinations


def check():
    # Four pairs. Even labels are the useful representatives.
    # Costs below order the two cheap, two middle, then four fillers.
    order = (0, 2, 4, 6, 1, 3, 5, 7)
    middle = {4, 6}
    checked = 0
    for basis in combinations(order, 2):
        if basis[0]//2 == basis[1]//2:
            continue
        bases = [frozenset((x, y)) for x, y in combinations(order, 2)
                 if x//2 != y//2]
        fixed = set(basis)
        cache = {}
        for mask in range(256):
            free = {x for x in order if mask >> x & 1}
            best = next(b for b in bases if b-free == fixed-free)
            blocked = {x//2 for x in fixed-free}
            useful = {x for x in free if x%2 == 0 and x//2 not in blocked}
            h = len(fixed & free)
            assert len((best & free) & middle) == min(
                max(0, h-len(useful-middle)), len(useful & middle))
            cache[mask] = best & free & middle
        for perm in permutations(order):
            mask = 0
            prev = cache[mask]
            for x in perm:
                mask |= 1 << x
                now = cache[mask]
                assert len(prev-now) <= 1
                if prev == middle:
                    assert now != {6}
                prev = now
            assert not prev
            checked += 1
    return checked


if __name__ == '__main__':
    print(check(), 'basis/release orders passed')
