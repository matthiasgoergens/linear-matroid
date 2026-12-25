"""Check the hidden-coordinate distribution and every single-bit exchange."""
from check_boundary import greedy
from itertools import product


def run(d):
    m = 2**d
    cols = [1 << i for i in range(m)] + [
        sum(1 << i for i in range(m) if i & j == i) for j in range(m)]
    used = set()
    cases = 0
    for j in range(d):
        pairs = [(s, s | (1 << j)) for s in range(m) if not (s >> j & 1)]
        edges = {(s, m+t) for s,t in pairs}
        assert used.isdisjoint(edges)
        used.update(edges)
        for bits in product((0,1), repeat=len(pairs)):
            order, answer = [], set()
            for (s,t), b in zip(pairs,bits):
                middle = [s, m+t] if b == 0 else [m+t, s]
                order.extend([t, *middle, m+s])
                answer.update([t,middle[0]])
            assert {i for i in range(d) if order.index(1 << i) < order.index(0)} == {j}
            assert set(greedy(cols, (), order)) == answer
            for s,t in pairs:
                swap = answer ^ {s, m+t}
                assert len(greedy(cols, (), swap)) == m
            cases += 1
    assert len(used) == d*m//2
    print(d, cases, 'orders', cases*m//2, 'swaps')


if __name__ == '__main__':
    for d in range(1,6):
        run(d)
