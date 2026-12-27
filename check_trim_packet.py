"""Compare trimmed packet scans with direct rank tests, in both orientations."""
from collections import Counter
from random import Random


def check(rank, edges, counts):
    n = len(rank).bit_length() - 1
    labels = range(n)
    down = [1 << i for i in labels]
    for i, j in sorted(edges):
        down[j] |= down[i]
    for s in range(1 << n):
        for b in (1, 2, 3):
            reserve = 0
            for y in labels:
                if s >> y & 1:
                    p = down[y]
                    for _ in range(b):
                        if not p:
                            break
                        p ^= 1 << (p.bit_length()-1)
                    reserve |= down[y] ^ p
            keys = [(down[y] & ~reserve).bit_length() for y in labels if s >> y & 1]
            if len(set(keys)-{0}) < sum(k > 0 for k in keys):
                counts['ties'] += 1
            F = {}
            seen = base = reserve
            for y in sorted((i for i in labels if s >> i & 1),
                            key=lambda i: (down[i] & ~reserve).bit_length()):
                key = (down[y] & ~reserve).bit_length()
                for z in labels:
                    if (down[y] & ~seen) >> z & 1 and rank[base | (1 << z)] > rank[base]:
                        F[key] = F.get(key, 0) | (1 << z)
                        base |= 1 << z
                seen |= down[y]
                assert rank[base] == rank[seen]
            false = 0
            for x in labels:
                if s >> x & 1:
                    continue
                bit = 1 << x
                earlier = bit-1
                A = reserve | (down[x] ^ bit)
                orig = 0
                local = down[x] ^ bit
                for y in labels:
                    if s >> y & 1:
                        if y < x:
                            orig |= down[y]
                        if not (down[y] & ~reserve & ~earlier):
                            A |= down[y]
                        if (down[y] & ~earlier).bit_count() <= b:
                            local |= down[y]
                assert local & ~A == 0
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
            full = (1 << n)-1
            dual = [a.bit_count()+rank[full ^ a]-rank[full]
                    for a in (int(f'{v:0{n}b}'[::-1], 2) for v in range(full+1))]
            check(dual, [(n-1-k,n-1-i) for i, k in edges], counts)
    assert counts['ties'] and counts['false']
    print(counts)
