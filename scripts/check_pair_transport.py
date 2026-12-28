"""All source masks, target masks and forecasts on small ordered matroids."""
from itertools import product
from check_mask_boundary import greedy


def audit(cols):
    n = len(cols)
    full = (1 << n)-1
    masks = range(full+1)
    F = [greedy(cols, s) for s in masks]
    K = [sum((F[s | (1 << i)] & (1 << i)) for i in range(n)) for s in masks]
    disagreement = sum((a ^ b).bit_count() for a in K for b in K)
    total = 0
    for z in masks:
        worst = [0]*(full+1)
        for t in masks:
            out = (F[t] & ~z).bit_count()
            miss = (t & z & ~F[t]).bit_count()
            worst[t & z] = max(worst[t & z], out+miss)
            for s in masks:
                assert out <= (s & ~t & z).bit_count() + (K[s] & ~z).bit_count()
                assert miss <= ((s & z & ~F[s]).bit_count() +
                                (t & ~s & z).bit_count() +
                                (K[s] & ~s & ~z).bit_count())
        total += K.count(z)*sum(worst[s & z] for s in masks)
    assert total <= disagreement


if __name__ == '__main__':
    for cols in product(range(4), repeat=4):
        audit(cols)
    for cols in ([1, 3, 2, 6, 4, 5], [1, 2, 4, 3, 6, 7], [0, 1, 0, 2, 3, 4]):
        audit(cols)
    print('All 259 matrices passed both transport bounds and the adaptive maximum.')
