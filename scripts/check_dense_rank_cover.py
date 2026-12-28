"""Check the dependent-row forest finish after contracting both shores."""
from collections import Counter
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from predecessor_forest import compress


def check(rank, order, rows, marks, rng, counts):
    weight = {x: i for i, x in enumerate(order)}
    support = {x: {b for b in rows if rank(rows - {b} | {x}) == len(rows)}
               for x in set(order) - rows - marks}
    active = {x: {b for b in support[x] - marks if weight[x] < weight[b]}
              for x in support}
    if any(len(a) > 2 for a in active.values()):
        return False
    earlier = {x: support[x] - marks - a for x, a in active.items()}
    earlier.update({b: set() for b in rows - marks})
    h = rank(marks)
    pool = compress(lambda s: rank(s | marks) - h, rows - marks, earlier,
                    lambda i, j: weight[i] < weight[j], rng)
    projected = scan(rank, marks, [x for x in order if x not in marks])
    assert pool is not None and projected <= pool and len(pool) <= len(rows - marks)
    assert projected == scan(rank, marks, [x for x in order if x in pool])
    assert projected <= scan(rank, set(), order)
    assert len(projected) == len(rows) - h
    counts['passed'] += 1
    counts['dependent rows'] += h > len(rows & marks)
    counts['projected rank saves'] += h < len(rows & marks) + rank(marks - rows)
    return True


def main():
    rng = Random(288)
    counts = Counter()
    for m in range(2, 34, 2):
        j = (1 << m) - 1
        cols = ([1 << i for i in range(2*m)]
                + [j | (1 << (m+i)) for i in range(m)]
                + [(j << m) | (1 << i) for i in range(m)])
        rank = binary(cols)
        s, d, h, y = [list(range(i*m, (i+1)*m)) for i in range(4)]
        assert rank(set(h+y)) == 2*m and rank(set(d+h)) == m+1
        assert check(rank, h+s+y+d, set(s+d), set(d+h), rng, counts)
    for _ in range(6000):
        if rng.randrange(2):
            elts = list(range(8))
            rank = vamos
        else:
            r = rng.randrange(3, 10)
            elts = list(range(2*r))
            rank = binary([1 << i for i in range(r)] +
                          [rng.randrange(1 << r) for _ in range(r)])
        rng.shuffle(elts)
        rows = scan(rank, set(), elts)
        rng.shuffle(elts)
        marks = {x for x in elts if rng.randrange(3) == 0}
        check(rank, elts, rows, marks, rng, counts)
    print(counts)


if __name__ == '__main__':
    main()
