"""Check exact penalties by enumerating all completions and test cyclic projections."""
from itertools import combinations, permutations
from collections import defaultdict
from check_boundary import greedy


def check_small():
    e = set(range(5))
    b = {0, 1, 2}
    count = 0
    for mask in range(64):
        cols = [1, 2, 4, mask & 7, mask >> 3]
        best = defaultdict(lambda: 10)
        for order in permutations(e):
            err = len(set(greedy(cols, (), order)) - b)
            for bits in range(32):
                seq = tuple(x for x in order if bits >> x & 1)
                best[seq] = min(best[seq], err)
        for seq, err in best.items():
            a = set(seq)
            pen = len(set(greedy(cols, b-a, seq)) - b)
            completion = tuple(b-a) + seq + tuple(e-b-a)
            assert pen == err == len(set(greedy(cols, (), completion))-b)
            count += 1
    print(count, 'exact minimum errors')


def cycle(s):
    # Columns are B, then H. P sends i to i+1 mod s.
    eye = [1 << i for i in range(2*s)]
    left = [eye[i] ^ eye[i+s] ^ eye[(i-1) % s+s] for i in range(s)]
    right = [eye[i] ^ eye[i+s] for i in range(s)]
    cols = eye + left + right
    b = set(range(2*s))
    h = {j+2*s for j in b}
    a = set(range(s)) | set(range(2*s, 3*s))
    assert len(greedy(cols, (), h)) == 2*s
    assert len(greedy(cols, (), (b-a) | (h&a))) == 2*s
    assert len(greedy(cols, (), (h-a) | (b&a))) == 2*s
    def test(seq):
        x = set(greedy(cols, b-a, seq))
        y = set(greedy(cols, h-a, seq))
        assert x == {min((i, i+2*s), key=seq.index) for i in range(s)}
        assert y == {min((i, (i+1)%s+2*s), key=seq.index) for i in range(s)}
        return len(x-b), len(y-h)
    order = tuple(x for i in reversed(range(s)) for x in [i, i+2*s])
    assert test(order) == (0, 1)
    if s <= 4:
        assert min(max(test(seq)) for seq in permutations(a)) == 1


if __name__ == '__main__':
    check_small()
    for s in range(2, 33):
        cycle(s)
    print('cyclic projections passed for sizes 2 through 32')
