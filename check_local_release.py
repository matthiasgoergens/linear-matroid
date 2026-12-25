"""Check block-local splitter outputs, compression and conditional cubic misses."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from random import Random

from check_batch_repair import scan
from check_boundary import greedy
from check_cross_release import subsets
from table_route import local_candidates, projected_blocks


def check(q, rank, seq, rng):
    ground = set(seq)
    basis = set(range(q))
    masks = range(1 << q)
    rows = [{i for i in basis if a & (1 << i)} for a in masks]
    answers = [scan(rank, basis-t, seq) for t in rows]
    priority = {x: i for i, x in enumerate(seq)}

    def least(batch):
        return [min(s, key=priority.get) for s in batch]

    def greatest(batch):
        return [max(s, key=priority.get) for s in batch]

    def order(domain):
        return sorted(domain, key=priority.get)

    def test(s, blocks):
        train, core = rows[s], answers[s]
        local = projected_blocks(lambda a: rank(core | a)-len(core),
                                 basis-train, ground-core, [t-train for t in blocks],
                                 least, greatest, rng)
        compressed = local_candidates(rank, ground, basis, train, core, blocks,
                                      order, least, greatest, rng)
        misses = []
        for t, found, kept in zip(blocks, local, compressed, strict=True):
            mask = sum(1 << i for i in t)
            true = answers[mask]
            expected = set().union(*(answers[s | sum(1 << i for i in j)]
                                     for k in (0, 1, 2) for j in combinations(t-train, k)))
            assert found == expected-core
            assert found <= answers[s | mask]-core and len(found) <= len(t-train)
            assert kept == scan(rank, basis-t, order(core)) | (found-(basis-t))
            assert len(kept) <= 2*len(t)
            prediction = scan(rank, basis-t, order(kept))
            assert true-prediction == true-expected
            assert len(true ^ prediction) <= 2*len(true-expected)
            misses.append(true-prediction)
        return misses

    active = families = 0
    for r in masks:
        n = r.bit_count()
        missed = {x: [] for x in answers[r]}
        for t in subsets(r):
            # Include the remaining rows in a second test so the shared
            # table has to separate equal nominees from different blocks.
            lost, _ = test(r ^ t, [rows[t], basis-rows[t]])
            for x in lost:
                missed[x].append(t)
        for family in missed.values():
            families += 1
            active += bool(family)
            assert all((a & b).bit_count() >= 3
                       for a, b in combinations_with_replacement(family, 2))
            for d in (4, 5):
                mass = sum((d-1)**(n-t.bit_count()) for t in family)
                assert mass * d**3 <= d**n

    # Independent training can also overlap any number of tests.
    for s in masks:
        blocks = [set() for _ in range(rng.randint(1, q+1))]
        for i in basis:
            rng.choice(blocks).add(i)
        test(s, blocks)
    return families, active


if __name__ == '__main__':
    rng = Random(905)
    total = positive = 0
    for q in range(1, 7):
        seq = list(range(q, 2*q)) + list(range(q))
        families, active = check(q, lambda a: min(q, len(a)), seq, rng)
        assert bool(active) == (q >= 3)
        total += families
        positive += active
    trials = 100
    for k in range(trials):
        q = rng.randint(1, 6)
        columns = [1 << i for i in range(q)]
        columns.extend(rng.randrange(1 << q) for _ in range(rng.randint(1, 2*q)))
        seq = list(range(len(columns)))
        rng.shuffle(seq)
        if k % 2:
            seq.sort(key=lambda x: x < q)

        @lru_cache(None)
        def binary_rank(a):
            return len(greedy(columns, (), a))

        families, active = check(q, lambda a: binary_rank(frozenset(a)), seq, rng)
        total += families
        positive += active
    print(trials, 'binary and 6 uniform matroids,', total, 'local miss families,',
          positive, 'nonempty')
