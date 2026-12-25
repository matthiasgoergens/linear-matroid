"""Check the prefix split, the noisy bound, and the uniform-block shortcut."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from prefix_blocks import assign, bad_labels, last_groups, predict, try_uniform, score, finest


def partitions(labels):
    if not labels:
        yield []
        return
    x, *tail = labels
    for blocks in partitions(tail):
        yield [{x}]+blocks
        for i, block in enumerate(blocks):
            yield blocks[:i] + [block | {x}] + blocks[i+1:]


def check(rank, seq, C, candidates, stats):
    B = set(seq)-C
    key = seq.index
    order = lambda s: sorted(s, key=key)
    greatest = lambda sets: [max(s, key=key) for s in sets]
    select = lambda s, k: set(order(s)[:k])
    solve = lambda minor, s: scan(minor, set(), order(s))
    truth = solve(rank, B | C)
    bseq = order(B)
    prefixes = [set(bseq[:i]) for i in range(len(B)+1)]
    actual = last_groups(rank, B, C, greatest)
    if not any(set(map(frozenset, blocks)) == set(map(frozenset, actual)) for blocks in candidates):
        candidates = [*candidates, actual]
    calls = []
    def least(pool):
        calls.append(len(pool))
        return min(pool, key=key)
    groups = finest(rank, B, C, least)
    assert len(calls) <= max(0, 2*len(B)-1)
    assert set().union(*(a for t,a in groups)) == B
    for t, a in groups:
        assert a == scan(rank, C-t, bseq)
    found_uniform = False
    for blocks in candidates:
        pairs = assign(rank, B, C, blocks)
        ans, bad = predict(rank, B, C, blocks, greatest, solve)
        assert len(ans) == len(C)
        assert bad == bad_labels(rank, B, C, pairs, greatest)
        assert len(truth-ans) <= len(bad)
        after = solve(rank, (B | C)-bad)
        assert (truth | ans) - bad <= after
        selected, marked, loss = score(rank, B, C, blocks, greatest, select)
        assert marked == bad and len(selected-ans) == loss
        assert len(selected-truth) <= len(marked)+loss
        assert (selected & ans)-bad <= after
        stats['partitions'] += 1
        stats['tight'] += bool(bad and len(truth-ans) == len(bad))

        direct = all(sum(rank(i | t)-len(i) for t in blocks) == len(C)-len(i)
                     for i in prefixes)
        assert direct == (not bad)
        if not direct:
            continue
        assert truth == ans
        assert all(any(t <= block for block in blocks) for t, _ in groups)
        assert all(a == scan(rank, C-t, bseq) for a, t in pairs)
        if all(rank(i | set(x)) == len(i) + min(k, rank(i | t)-len(i))
               for t in blocks for i in prefixes
               for k in range(len(t)+1) for x in combinations(t, k)):
            assert not found_uniform
            found_uniform = True
            assert set(map(frozenset, actual)) == set(map(frozenset, blocks))
            stats['uniform'] += 1
            stats['mixed'] += 1 < len(blocks) < len(C)
    shortcut = try_uniform(rank, B, C, greatest, select)
    assert not found_uniform or shortcut is not None
    assert shortcut is None or shortcut == truth
    stats['successes'] += shortcut is not None
    stats['instances'] += 1
    return found_uniform


def main():
    stats = Counter()
    rng = Random(415711)
    check(lambda _: 0, [], set(), [[]], stats)
    # Two interleaved rank-two blocks. Later B columns include earlier
    # columns from the other block, so this is not a direct sum on B union C.
    rank = binary([3, 15, 13, 6, 1, 2, 4, 8])
    C = set(range(4, 8))
    assert rank({0, 2, 4, 5}) > 2
    for _ in range(50):
        seq = list(range(4))
        for x in C:
            seq.insert(rng.randrange(len(seq)+1), x)
        assert check(rank, seq, C, list(partitions(C)), stats)

    # Every invertible binary 3-by-3 matrix, every B order and partition.
    C = set(range(3, 6))
    for v in product(range(1, 8), repeat=3):
        rank = binary([*v, 1, 2, 4])
        if rank(set(range(3))) != 3:
            continue
        for p in permutations(range(3)):
            seq = list(p)
            for x in C:
                seq.insert(rng.randrange(len(seq)+1), x)
            check(rank, seq, C, list(partitions(C)), stats)

    for i in range(450):
        r = rng.randint(2, 7)
        C = set(range(r, 2*r))
        if i % 3 == 0:
            r, C, rank = 4, {0, 2, 4, 6}, vamos
        elif i % 3 == 1:
            rank = lambda s: min(len(s), r)
        else:
            while True:
                columns = [rng.randrange(1, 2**r) for _ in C] + [1 << j for j in range(r)]
                rank = binary(columns)
                if rank(set(range(r))) == r:
                    break
        seq = rng.sample(range(2*r), 2*r)
        check(rank, seq, C, rng.sample(list(partitions(C)), 2), stats)
    assert stats['tight'] and stats['mixed'] and stats['successes'] < stats['instances']
    print(dict(stats))


if __name__ == '__main__':
    main()
