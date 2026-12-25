"""Test exchange offsets, restricted words and the independent-slot code."""
from math import factorial, prod
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_hidden_packets import exchanges


def trial(rng, rank, n):
    seq = rng.sample(range(n), n)
    name = [rng.randrange(rng.randrange(1, n+1)) for _ in seq]
    first = list(dict.fromkeys(name))
    pid = {x: first.index(i) for x, i in zip(seq, name)}
    ids = range(len(first))
    w = max(max(pid[x] for x in seq[:j+1])-pid[y] for j, y in enumerate(seq))
    edges = exchanges(rank, frozenset(seq), scan(rank, set(), seq))
    for i in ids:
        incoming = [pid[x] for x, y in edges if pid[y] == i != pid[x]]
        outgoing = [pid[y] for x, y in edges if pid[x] == i != pid[y]]
        for candidates, choose in [(incoming, max), (outgoing, min)]:
            if candidates:
                q = choose(candidates)
                assert abs(q-i) <= max(w, min(abs(t-i) for t in candidates))
    for j, x in enumerate(seq):
        for k, y in enumerate(seq):
            assert abs(pid[x]-pid[y]) <= w+abs(j-k)
    # A terminal order can be any subsequence. Decode its packet word
    # from relative indices in the globally ordered list of present packets.
    sub = [x for x in seq if rng.randrange(4)]
    present = sorted({pid[x] for x in sub})
    left = set(present)
    missing = 0
    word = []
    for x in sub:
        j = present.index(pid[x])
        assert abs(j-missing) <= w+1
        word.append(j)
        left.discard(pid[x])
        missing = present.index(min(left)) if left else len(present)
    sizes = [word.count(j) for j in range(len(present))]
    spans = [len(word)-word[::-1].index(j)-word.index(j) for j in range(len(present))]
    assert sum(spans) <= (w+1)*len(word)
    volume = prod(a**b for a, b in zip(spans, sizes))
    assert volume <= (3*(w+1))**len(word)*prod(factorial(b) for b in sizes)
    return w


if __name__ == '__main__':
    rng = Random(811)
    widths = set()
    for _ in range(1500):
        cols = rng.choices(range(16), k=8)
        for rank in (vamos, lambda s: len(greedy(cols, (), s))):
            widths.add(trial(rng, rank, 8))
    print('3000 trials, widths', sorted(widths))
