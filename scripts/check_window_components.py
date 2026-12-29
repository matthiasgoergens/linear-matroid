"""Audit component histories of completed interval minors and reversed duals."""
from itertools import product
from random import Random

from check_window_decoder import rank


def subsets(A):
    X = A
    while X:
        yield X
        X = (X-1) & A


def components(r, A):
    if not r[A]:
        return []  # Ignore loops throughout.
    for X in subsets(A):
        if X != A and r[X] + r[A ^ X] == r[A]:
            return components(r, X) + components(r, A ^ X)
    return [A]


def signature(r, A):
    return A, tuple(r[X] for X in subsets(A))


def track(history, k):
    E = len(history[0])-1
    n = E.bit_count()
    blocks = [1 << i for i in range(n)]
    seen, recorded = set(), set()
    changes = parts = merges = splits = 0
    for old, r in zip(history, history[1:]):
        current = components(r, E)
        small = [C for C in current if r[C] <= k and C.bit_count() >= 2]
        seen.update(signature(r, C) for C in small)

        before = sum(old[A] for A in blocks)
        next_blocks = []
        for A in blocks:
            pieces = components(r, A)
            if signature(old, A) != signature(r, A):
                assert r[A] < old[A] <= k
                changes += 1
                parts += len(pieces)
                splits += len(pieces) > 1
                assert len(pieces) <= r[A]
                recorded.update(signature(r, B) for B in pieces)
            else:
                assert pieces == [A]
            assert sum(r[B] for B in pieces) == r[A]
            assert all(any(not B & ~C for C in current) for B in pieces)
            next_blocks.extend(pieces)
        blocks = next_blocks
        for C in small:
            inside = [B for B in blocks if B & C]
            assert sum(inside) == C
            if len(inside) > 1:
                merges += 1
                blocks = [B for B in blocks if not B & C] + [C]
                recorded.add(signature(r, C))
        after = sum(r[A] for A in blocks)
        assert after <= before and changes + after <= n
        assert seen <= recorded
    assert changes <= n and parts <= (k-1)*changes and merges <= n + parts - changes
    assert len(seen) <= parts + merges <= max(1, 2*k-2)*n <= (2*k+2)*n
    return len(seen), splits, merges


def audit(columns, windows):
    n = len(columns)
    E = (1 << n)-1
    masks = range(E+1)
    r = [rank(columns, A) for A in masks]
    history = []
    for t in range(max(b for a, b in windows)+2):
        expired = sum(1 << i for i, (_, b) in enumerate(windows) if b < t)
        unborn = sum(1 << i for i, (a, _) in enumerate(windows) if a > t)
        history.append([r[expired | (A & ~unborn)]-r[expired] + (A & unborn).bit_count()
                        for A in masks])
    dual = [[A.bit_count() + h[E ^ A] - h[E] for A in masks] for h in reversed(history)]
    for h in (history, dual):
        assert h[0] == [A.bit_count() for A in masks]
        for old, new in zip(h, h[1:]):
            for i in range(n):
                x = 1 << i
                assert all(old[A | x]-old[A] >= new[A | x]-new[A] for A in masks)
    return [track(h, k) for h in (history, dual) for k in range(1, n+1)]


if __name__ == '__main__':
    results = []
    for cols in product(range(4), repeat=3):
        for windows in product(((1, 1), (1, 2), (2, 2)), repeat=3):
            results.extend(audit(cols, windows))
    rng = Random(513)
    for _ in range(250):
        n = rng.randint(4, 8)
        dim = rng.randint(2, n)
        cols = [rng.randrange(1 << dim) for _ in range(n)]
        windows = [sorted((rng.randint(1, 6), rng.randint(1, 6))) for _ in cols]
        results.extend(audit(cols, windows))
    total, splits, merges = map(sum, zip(*results))
    assert splits and merges
    print(f"{len(results)} histories with rank cutoffs, {total} distinct components "
          f"summed over runs, {splits} nontrivial splits, {merges} merges.")
