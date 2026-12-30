"""Check the analysis-only binary code and its prefix property."""
from itertools import permutations, product
from check_release_screen import subsets
from check_batch_compression import greedy, insert


def check(cols, order):
    rows = {0, 1}
    v = set(order)-rows
    g = greedy(cols, order, set(), set(order)) & v
    cheap = {y: rows.intersection(order[:order.index(y)]) for y in v}

    def escapes(y, labels):
        basis = {}
        for x in labels:
            insert(basis, cols[x])
        return insert(basis, cols[y])

    def scan(d, bit):
        earlier = set()
        batch = set()
        for y in order:
            if y in rows:
                continue
            if y in g:
                fail = y in d
            else:
                fail = escapes(y, earlier | cheap[y]) and bit(y)
            if fail:
                batch.add(y)
            else:
                earlier.add(y)
        return batch

    codes = {}
    for h in subsets(v):
        batch = {y for y in v if escapes(y, h | cheap[y])}
        d = frozenset(g & batch)
        bits = []

        def encode(y):
            bits.append(y in batch)
            return bits[-1]

        assert scan(d, encode) == batch
        assert len(bits) <= len(batch)  # |batch|-|d| ones and at most |d| zeros
        tape = iter(bits)
        assert scan(d, lambda y: next(tape)) == batch
        assert next(tape, None) is None
        words = codes.setdefault(d, set())
        word = tuple(bits)
        for other in words:
            common = min(len(word), len(other))
            assert other == word or other[:common] != word[:common]
        words.add(word)


if __name__ == '__main__':
    for extra in product(range(4), repeat=3):
        for order in permutations(range(5)):
            check([1, 2, *extra], order)
    print('7680 ordered binary instances, all 61440 seed sets passed')
