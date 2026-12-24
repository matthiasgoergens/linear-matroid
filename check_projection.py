"""Exhaust all 256 half samples on each of 300 binary instances."""
from random import Random
from check_boundary import greedy


def check():
    rng = Random(114)
    n = 8
    for _ in range(300):
        cols = [rng.randrange(64) for _ in range(n)]
        order = rng.sample(range(n), n)
        optimum = greedy(cols, (), order)
        k = rng.randrange(len(optimum)+1)
        # Change P to an arbitrary independent set of the chosen size.
        other = sorted(greedy(cols, (), rng.sample(order, n)))
        p = set(rng.sample(other, k))
        keep_total = sample_rank = 0
        for mask in range(1 << n):
            sample = [x for x in order if mask >> x & 1 and x not in p]
            c = greedy(cols, p, sample)
            valid = []
            for i, x in enumerate(order):
                if x in c:
                    continue
                low = set(order[:i])
                if greedy(cols, p | (low & c), [x]):
                    assert greedy(cols, p | (low & set(sample)), [x])
                    continue
                assert not greedy(cols, p | (low & set(sample)), [x])
                assert greedy(cols, c | set(valid), [x]) == greedy(cols, (low & c) | set(valid), [x])
                valid.append(x)
            f = greedy(cols, c, valid)
            assert len(f) == len(p)
            assert not ((set(valid)-f) & optimum)
            keep_total += n-len(valid)
            sample_rank += len(c)
        assert keep_total == 2*sample_rank
    print('76800 binary sample instances passed')


if __name__ == '__main__':
    check()
