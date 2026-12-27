"""Check packet thresholds against all legal extensions on small instances."""
from itertools import permutations
from random import Random
from collections import Counter


def check(rank, edges, stats):
    n = len(rank).bit_length()-1
    labels = range(n)
    sets = range(1 << n)
    members = [[x for x in labels if a >> x & 1] for a in sets]
    down = [1 << x for x in labels]
    for i, j in sorted(edges):
        down[j] |= down[i]

    # True order is increasing ID. Enumerate premises invalidated by
    # each extension, without using downset ranks for implication.
    rules = [set(s for s in sets if not s >> x & 1) for x in labels]
    for seq in permutations(labels):
        if any(seq.index(i) > seq.index(j) for i, j in edges):
            continue
        a = 0
        for x in seq:
            if rank[a | 1 << x] > rank[a]:
                rules[x].difference_update([s for s in rules[x] if not s & ~a])
            a |= 1 << x
    for sample in sets:
        # Tag basis elements by the first packet in which they occur.
        F = [0]*n
        base = seen = 0
        for key in members[sample]:
            for y in members[down[key] & ~seen]:
                if rank[base | 1 << y] > rank[base]:
                    F[key] |= 1 << y
                    base |= 1 << y
            seen |= down[key]
            assert rank[base] == rank[seen]
        for x in labels:
            if sample >> x & 1:
                continue
            X = down[x]

            def gain(a):
                return rank[a | X] - rank[a]

            def win(a):
                return rank[a | X] > rank[a | (X ^ (1 << x))]

            # Sentinels -1 and n mean unconditional and absent loss.
            expected = min((max(members[s], default=-1) for s in rules[x]
                            if not s & ~sample), default=n)
            prefix = sum(F[y] for y in members[sample] if y < x)
            assert win(prefix) == (expected > x)
            for cap in (1, 2, 4, n+1):
                stats['requests'] += 1
                a = base
                turning = n if win(a) else None
                for y in reversed(members[sample]):
                    if gain(a ^ F[y]) > gain(a):
                        a ^= F[y]
                        if turning is None and win(a):
                            turning = y
                        if gain(a)-gain(base) >= cap:
                            break
                if turning is not None:
                    assert turning == expected
                    if turning != n:
                        stats['turns'] += 1
                elif gain(a)-gain(base) < cap:
                    assert expected == -1
                elif y < x:
                    assert expected < x
                else:
                    stats['overflow'] += 1
                    assert gain(prefix)-gain(base) >= cap
                    # Every equal-value subset of heavier packets must work.
                    for z in sets:
                        if z & ~sample or any(i <= x for i in members[z]):
                            continue
                        remaining = base ^ sum(F[i] for i in members[z])
                        if gain(remaining) == gain(prefix):
                            assert win(remaining) == win(prefix)


if __name__ == '__main__':
    rng = Random(2451)
    stats = Counter()
    for n in range(3, 8):
        for j in range(8):
            span = [{0}]
            for _ in range(n):
                c = rng.randrange(1 << (n//2+1))
                span += [s | {v ^ c for v in s} for s in span]
            rank = [len(s).bit_length()-1 for s in span]
            full = (1 << n)-1
            edges = [(i, k) for i in range(n) for k in range(i+1, n)
                     if rng.random() < j/10]
            check(rank, edges, stats)
            rev = [int(f'{a:0{n}b}'[::-1], 2) for a in range(full+1)]
            dual = [a.bit_count() + rank[full ^ a] - rank[full] for a in rev]
            check(dual, [(n-1-k, n-1-i) for i, k in edges], stats)
    assert stats['turns'] and stats['overflow']
    print(stats)
