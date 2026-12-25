"""Check directional exchange conflicts on a sample sorted into tied blocks."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from random import Random
from check_batch_updates import binary_bases


def trial(n, bases, block):
    """block maps each sampled label to its zero-based block index."""
    S = frozenset(block)
    exchanges = {}
    for A in bases:
        edges = {(x, y) for x in A for y in range(n) if y not in A
                 and ((A - {x}) | {y}) in bases}
        if all(block[x] <= block[y] for x, y in edges if x in S and y in S):
            exchanges[A] = edges
    assert exchanges

    @lru_cache(None)
    def rank(labels):
        return max(len(labels & D) for D in bases)

    stats = Counter(instances=1)
    pivots = {i: x for x, i in block.items()}  # sample insertion order is cheap first
    votes = defaultdict(list)
    for A, B in permutations(exchanges, 2):
        C, X, W = A & B, A - B, B - A
        T = S & X
        K = set()
        R = defaultdict(set)
        for w in W:
            H = max((block[y] for y in T if (y, w) in exchanges[A]), default=-1)
            L = min((block[z] for z in T if (w, z) in exchanges[B]), default=n)
            if H > L:
                K.add(w)
            elif H == L:
                R[H].add(w)
        assert K.isdisjoint(S)
        bill = 0
        reps = set()
        for i, tied in sorted(R.items()):
            # Greedily choose a basis over earlier rows.
            local = set()
            prefix = C | (X - T) | {y for y in T if block[y] < i}
            for w in sorted(tied):
                if rank(prefix | local | {w}) > rank(prefix | local):
                    local.add(w)
            reps.update(local)
            assert 1 <= len(local) <= sum(block[y] == i for y in T)
            bill += rank(prefix | tied) - rank(prefix)
        D = C | (X - T)
        assert rank(D | reps) == len(D) + bill
        assert rank(D | reps | K) == len(A)
        assert len(T) <= len(K) + bill
        # Check that the maximum of the earlier block routes every vote.
        for w in K:
            y = max((a for a in T if (a, w) in exchanges[A]), key=block.get)
            z = min((a for a in T if (w, a) in exchanges[B]), key=block.get)
            assert block[z] < block[y]
            votes[w].append((block[z], A, B))
        stats['ordered pairs'] += 1
        stats['positive'] += bool(T)
        stats['tight positive'] += len(T) == len(K) + bill > 0
        stats['strict conflicts'] += bool(K)
        stats['multiple tie blocks'] += len(R) > 1
        stats['rank saves'] += bill < sum(map(len, R.values()))
        stats['both terms needed'] += max(len(K), bill) < len(T)
    # Either outcome at the median refutes at least half the voting pairs.
    for w, records in votes.items():
        i = sorted(v[0] for v in records)[len(records)//2]
        assert i in pivots
        for cheaper in [True, False]:
            killed = 0
            for _, A, B in records:
                if cheaper:
                    killed += any(a in S and block[a] > i for a, x in exchanges[A] if x == w)
                else:
                    killed += any(a in S and block[a] <= i for x, a in exchanges[B] if x == w)
            assert 2*killed >= len(records)
        stats['median rows'] += 1
    return stats


if __name__ == '__main__':
    rng = Random(39207)
    total = Counter()
    for j in range(500):
        n = rng.randint(3, 9)
        if j % 5 == 0:
            bases = set(map(frozenset, combinations(range(n), n//2)))
        else:
            dim = rng.randint(1, n)
            bases = binary_bases([rng.getrandbits(dim) for _ in range(n)])
        sample = rng.sample(range(n), rng.randint(1, n))
        block = {}
        i = 0
        for x in sample:
            if block and rng.randrange(2):
                i += 1
            block[x] = i
        total.update(trial(n, bases, block))
    assert total['tight positive'] and total['multiple tie blocks']
    assert total['rank saves'] and total['both terms needed']
    print(dict(total))
