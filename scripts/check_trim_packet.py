"""Compare trimmed packet scans with direct rank tests, in both orientations."""
from collections import Counter
from random import Random


def check(rank, edges, counts, compress=False):
    n = len(rank).bit_length() - 1
    labels = range(n)
    down = [1 << i for i in labels]
    for i, j in sorted(edges):
        down[j] |= down[i]
    reps = down.copy()
    if compress:
        for i in labels:
            for j in reversed(labels):
                cut = reps[i] & ~(1 << j)
                if rank[cut] == rank[reps[i]]:
                    reps[i] = cut
            assert reps[i].bit_count() == rank[down[i]]
    for s in range(1 << n):
        for b in (1, 2, 3):
            reserve = 0
            for y in labels:
                if s >> y & 1:
                    p = reps[y]
                    for _ in range(b):
                        if not p:
                            break
                        p ^= 1 << (p.bit_length()-1)
                    reserve |= reps[y] ^ p
            keys = [(reps[y] & ~reserve).bit_length() for y in labels if s >> y & 1]
            if len(set(keys)-{0}) < sum(k > 0 for k in keys):
                counts['ties'] += 1
            F = {}
            seen = base = reserve
            for y in sorted((i for i in labels if s >> i & 1),
                            key=lambda i: (reps[i] & ~reserve).bit_length()):
                key = (reps[y] & ~reserve).bit_length()
                for z in labels:
                    if (reps[y] & ~seen) >> z & 1 and rank[base | (1 << z)] > rank[base]:
                        F[key] = F.get(key, 0) | (1 << z)
                        base |= 1 << z
                seen |= reps[y]
                assert rank[base] == rank[seen]
            false = 0
            for x in labels:
                bit = 1 << x
                earlier = bit-1
                A = reserve | (down[x] ^ bit)
                orig = 0
                local = down[x] ^ bit
                for y in labels:
                    if s >> y & 1:
                        if y < x:
                            orig |= down[y]
                        if not (reps[y] & ~reserve & ~earlier):
                            A |= reps[y]
                        late = down[y] & ~earlier
                        cost = rank[late] if compress else late.bit_count()
                        if cost <= b:
                            if late.bit_count() > b:
                                counts['rank_only'] += 1
                            local |= down[y]
                assert rank[local | A] == rank[A]
                loss = rank[A | bit] == rank[A]
                if loss and rank[earlier | bit] > rank[earlier]:
                    false += 1
                prefix = reserve | sum(v for k, v in F.items() if k <= x)
                assert rank[prefix | down[x]]-rank[prefix] <= rank[orig | down[x]]-rank[orig]
                a = base
                for k in sorted(F, reverse=True):
                    if k <= x:
                        break
                    u = a ^ F[k]
                    if rank[u | down[x]]-rank[u] > rank[a | down[x]]-rank[a]:
                        a = u
                assert loss == (rank[a | down[x]] == rank[a | (down[x] ^ bit)])
                counts['tests'] += 1
            assert false <= rank[reserve]
            counts['false'] += false


if __name__ == '__main__':
    rng = Random(176)
    counts = Counter()
    for n in range(3, 9):
        for j in range(10):
            span = [{0}]
            for _ in range(n):
                c = rng.randrange(1 << (n//2+1))
                span += [s | {v ^ c for v in s} for s in span]
            rank = [len(s).bit_length()-1 for s in span]
            edges = [(i, k) for i in range(n) for k in range(i+1, n)
                     if rng.random() < j/12]
            check(rank, edges, counts)
            check(rank, edges, counts, True)
            full = (1 << n)-1
            dual = [a.bit_count()+rank[full ^ a]-rank[full]
                    for a in (int(f'{v:0{n}b}'[::-1], 2) for v in range(full+1))]
            for mode in (False, True):
                check(dual, [(n-1-k,n-1-i) for i, k in edges], counts, mode)
    assert counts['ties'] and counts['false']
    print(counts)
