"""Check the release error identity independently via sums of actual bases."""
from itertools import combinations_with_replacement


def subsets(mask):
    original = mask
    while mask:
        yield mask
        mask = (mask - 1) & original
    yield 0


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def families(n):
    for rank in range(n + 1):
        pool = [x for x in range(1 << n) if x.bit_count() == rank]
        for index in range(1, 1 << len(pool)):
            bases = {x for i, x in enumerate(pool) if index >> i & 1}
            if all(any((a ^ i ^ j) in bases for j in bits(b & ~a))
                   for a in bases for b in bases for i in bits(a & ~b)):
                yield bases


def walk(full, sample, target, score):
    # Dynamic programming over all admissible intermediate sets.
    best = {0: 0}
    lower, upper = 0, full ^ target
    for bit in [*bits(sample), 0]:
        if bit & target:
            upper |= bit
        else:
            lower |= bit
        nxt = {}
        for u, old in best.items():
            for extra in subsets(upper & ~u):
                w = u | extra
                if lower & ~w:
                    continue
                cost = max(score[u | z] for z in subsets(extra)) - score[u]
                if w not in nxt or nxt[w] > old + cost:
                    nxt[w] = old + cost
        best = nxt
    return best[full]


def check(n, q):
    full = (1 << n) - 1
    tests = count = 0
    for bases in families(n):
        count += 1
        rank = [max((a & z).bit_count() for a in bases) for z in range(full + 1)]
        vectors = {tuple(sum(bool(a & bit) for a in bs) for bit in bits(full))
                   for bs in combinations_with_replacement(bases, q)}
        for s in subsets(full):
            # Ascending label order suffices by closure under relabelling.
            # Each distinct exterior assignment tests every forecast inducing it.
            outputs = {}
            for v in vectors:
                frozen = tuple(0 if s >> i & 1 else x for i, x in enumerate(v))
                outputs[frozen] = max(outputs.get(frozen, v), v)
            for frozen, c in outputs.items():
                base = [sum(x for i, x in enumerate(frozen) if z >> i & 1) - q * r
                        for z, r in enumerate(rank)]
                for t in subsets(s):
                    score = [v + q * (z & t).bit_count() for z, v in enumerate(base)]
                    loss = sum(q - x for i, x in enumerate(c) if t >> i & 1)
                    assert walk(full, s, t, score) == loss, (bases, q, s, t, frozen, c)
                    tests += 1
    print(n, 'labels,', q, 'copies,', count, 'matroids,', tests, 'checks')


if __name__ == '__main__':
    for copies in (2, 3):
        check(4, copies)
