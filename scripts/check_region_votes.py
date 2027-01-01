"""Compare longitudinal and slot sweeps on the hidden homogeneous chain."""
from itertools import product


def check(bits, width):
    # The two time bands of a group each contain width distinct labels.
    q = 2 * width
    m = len(bits)
    weight = {}
    for i, early in enumerate(bits):
        for b in range(2):
            times = (10*i, 10*i+11) if b == early else (10*i+9, 10*i+12)
            for j in range(q):
                weight[i, b, j] = width*times[j//width] + j % width
    assert len(set(weight.values())) == len(weight)

    def solve(key):
        left = [1]*width + [2]*((m-1)*width) + [1]*width
        winners = set()
        for x in sorted(weight, key=key):
            i, _, j = x
            slot = width*i + j
            if left[slot]:
                winners.add(x)
                left[slot] -= 1
        assert not any(left)
        return frozenset(winners)

    true = solve(weight.get)
    assert true == {x for x in weight if x[1] == bits[x[0]]}
    for k in range(q):
        grouped = solve(lambda x: (weight[x[0], x[1], k], x[2]))
        expected = set()
        for x in weight:
            i, b, j = x
            slot = i + j//width
            if (slot in (0, m) and b == bits[i]) or (0 < slot < m and j >= width):
                expected.add(x)
        assert grouped == expected
    # The row solves, in contrast, recover each bit at either incident slot.
    return true, grouped


def main():
    for width in [1, 2, 5]:
        results = [check((0, *xs, 1), width) for xs in product(range(2), repeat=8)]
        assert len(set(x for x, _ in results)) == len(results)
        assert len(set(x for _, x in results)) == 1
        print(f'width {width}: {len(results)} optima, one common sweep result')


if __name__ == '__main__':
    main()
