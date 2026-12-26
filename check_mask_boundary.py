"""Exact integer enumeration of the displacement bonus and mask stability."""

from itertools import product


def greedy(cols, mask):
    span = {0}
    picked = 0
    for i, col in enumerate(cols):
        if mask >> i & 1 and col not in span:
            picked |= 1 << i
            span |= {v ^ col for v in span}
    return picked


def check(cols, num, den):
    n = len(cols)
    full = (1 << n) - 1
    mass = den**n
    bases = [greedy(cols, s) for s in range(full + 1)]
    freq = [0] * n
    total = bonus = arcs = 0
    for s, basis in enumerate(bases):
        w = num**s.bit_count() * (den-num)**(n-s.bit_count())
        live, victims = basis, 0
        for j in range(n):
            x = 1 << j
            if s & x:
                continue
            nxt = bases[s | x]
            live |= nxt & x
            dropped = basis & ~nxt
            assert dropped.bit_count() <= 1
            arcs += w * dropped.bit_count()
            # Independently implement the heaviest exchangeable element rule.
            sup = basis | x
            candidates = [i for i in range(n) if sup >> i & 1 and
                          greedy(cols, sup ^ (1 << i)) == sup ^ (1 << i)]
            if greedy(cols, sup) != sup:
                b = 1 << max(candidates)
                if b != x:
                    victims |= b
                    assert dropped == b
                else:
                    assert not dropped
            else:
                assert not dropped
        assert not (bases[full] & (~live | victims))
        for i in range(n):
            freq[i] += w * ((live >> i) & 1)
        total += w * live.bit_count()
        bonus += w * victims.bit_count()
    var = sum(v * (mass-v) for v in freq)
    assert num * total == den * sum(num**s.bit_count() * (den-num)**(n-s.bit_count())
                                   * b.bit_count() for s, b in enumerate(bases))
    assert num**2 * var**2 <= bonus * arcs * den**2 * mass**2
    assert arcs <= n * mass


if __name__ == '__main__':
    count = 0
    for cols in product(range(4), repeat=5):
        for num, den in [(1, 4), (1, 3), (1, 2)]:
            check(cols, num, den)
            count += 1
    print(f'{count} instances and rates, all 32 masks each')
