"""Exact half-mask transfer and two-basis padding on small binary matroids."""

from itertools import product

from check_mask_boundary import greedy


def check(cols):
    n = len(cols)
    mass = 1 << n
    all_masks = range(mass)
    full = mass - 1
    opt = [greedy(cols, s) for s in all_masks]
    rank = [b.bit_count() for b in opt]
    k = rank[full]
    keys = [1 << i for i in range(n)]
    alive = [sum(opt[s | i] & i for i in keys) for s in all_masks]
    # All expectations below have common denominator mass squared.
    deficit = sum(k-r for r in rank) * mass
    diff = missing = residual = padding = removed = final = 0
    for a in sorted(set(alive)):
        count = alive.count(a)
        assert not opt[full] & ~a
        err = sum(k-rank[a & t] for t in all_masks)
        residual += count * err
        diff += count * sum((a ^ b).bit_count() for b in alive)
        missing += count * sum((b & ~a).bit_count() for b in opt)
        t = max(all_masks, key=lambda b: rank[a & b] + rank[a & ~b])
        # Use only unweighted independence tests to pick independent lists.
        parts = [opt[a & t], opt[a & ~t]]
        keep = parts[0] | parts[1]
        dummy = []
        for p in parts:
            for i in keys:
                if i & a and rank[p | i] > rank[p]:
                    p |= i
                    dummy.append(cols[i.bit_length()-1])
            assert rank[p] == k
        deleted = (a & ~keep).bit_count()
        assert len(dummy) * mass <= 2 * err
        padding += count * len(dummy) * mass
        removed += count * deleted * mass
        real = [i for i in keys if i & keep]
        padded = [cols[i.bit_length()-1] for i in real] + dummy
        assert len(padded) == 2*k
        winners = greedy(padded, (1 << (2*k))-1)
        for j, i in enumerate(real):
            if not winners >> j & 1:
                assert not opt[full] & i
        loss = sum(k-greedy(padded, s).bit_count() for s in range(1 << (2*k)))
        assert loss * 2 * mass <= (2*err + deleted*mass) * (1 << (2*k))
        final += count * loss
    assert 4 * missing == diff
    assert residual <= deficit + missing
    assert padding <= 2 * residual
    assert 2 * removed <= diff
    assert 2 * final * mass <= (2 * deficit + diff) * (1 << (2*k))


if __name__ == '__main__':
    for columns in product(range(8), repeat=5):
        check(columns)
    print('32768 ordered binary matrices, all half-mask pairs and padded outputs')
