"""Test relative line orders using only comparisons of parameters on each line."""
from random import Random


def candidates(bits, shared, earlier):
    # F = H + A + B, where H labels low bits, B high bits.
    L = 1 << shared
    split = shared + (bits-shared)//2
    left = range(0, 1 << split, L)
    right = range(0, 1 << bits, 1 << split)
    def pattern(line, offset):
        return sum(earlier(line, offset+i, offset+i+1) << (i//2)
                   for i in range(0, L, 2))
    first = {a:pattern(0,a) for a in left}
    second = {b:pattern(1,b) for b in right}
    # Preindex translations inside H. No extra comparisons.
    shifts = {}
    for a, word in first.items():
        for d in range(L):
            target = sum((((word >> ((i ^ d)//2)) & 1) ^ (d & 1)) << (i//2)
                         for i in range(0,L,2))
            shifts.setdefault(target, []).append(a ^ d)
    return {a ^ b for b, word in second.items() for a in shifts.get(word, [])}


def solve(bits, shared, perm, shift):
    queries = 0
    def compare(line, i, j):
        nonlocal queries
        queries += 1
        d = shift if line else 0
        return perm[i ^ d] < perm[j ^ d]
    got = candidates(bits, shared, compare)
    assert shift in got
    return got, queries


if __name__ == '__main__':
    # All possible orientations on 8 symbols. A false shift other
    # than 1 survives exactly 1/4 of the orientations.
    for shift in range(8):
        counts = [0]*8
        for mask in range(16):
            order = [i ^ ((mask >> (i//2)) & 1) for i in range(8)]
            for x in solve(3, 3, order, shift)[0]:
                counts[x ^ shift] += 1
        assert counts == [16,0]+[4]*6
    print('128 exhaustive orientation/offset tests')
    rng = Random(135)
    for bits in (10, 14, 18):
        q = 1 << bits
        for _ in range(10):
            digits = list(range(q))
            rng.shuffle(digits)
            shift = rng.randrange(q)
            got, cost = solve(bits, 7, digits, shift)
            assert got == {shift}
        print(f'q={q}, 10 unique decodes, {cost} comparisons per offset')
