"""Shared coins across rows and opposite polarities. Exhaust all
common samples with integer weights at p=1/8 on tiny batches."""
from itertools import product
from random import Random
from check_batch_repair import scan
from check_joint_forest import family
from check_square_repair import repair


def trial(n, rng):
    ids = set(range(n))
    order = rng.sample(range(n), n)
    batch = []
    for rank in family(n, rng):
        ground = {x for x in ids if rng.randrange(6)}
        prediction = {x for x in ground if rng.randrange(2)}
        seq = [x for x in order if x in ground]
        batch.append((rank, seq, prediction, scan(rank, set(), seq)))
    k = sum(len(b ^ g) for _, _, b, g in batch)
    cost = hits = 0
    for flags in product([0, 1], repeat=n):
        sample = {x for x in ids if flags[x]}
        stages = [set(), set(), set()]
        kept = wrong = 0

        def report(grounds, errors, lists):
            nonlocal kept, wrong
            a, b, c, d = grounds
            v, u, w, z = lists
            assert a <= sample and b | c <= sample | v | u and d <= w | z
            stages[0].update(a)
            stages[1].update(b | c)
            stages[2].update(d)
            kept += sum(map(len, lists))
            wrong += sum(x+y for x, y in errors)

        for rank, seq, pred, truth in batch:
            assert repair(rank, seq, pred, [sample], report) == truth
        m = sum(map(len, stages))
        assert m <= 2*len(sample)+kept and wrong <= 2*k
        weight = 7**(n-len(sample))
        cost += weight*m
        hits += weight*kept
    assert hits <= 8**n*16*k
    assert 4*cost <= 8**n*(n+64*k)
    return len(batch)


if __name__ == '__main__':
    rng = Random(3520)
    sizes = [trial(n, rng) for n in (4, 5, 6, 8) for _ in range(10)]
    print(len(sizes), 'batches,', sum(sizes), 'rows, all common samples passed')
