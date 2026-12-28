"""Check the hidden sample charge and retry over all sample masks."""
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, B, order, k):
    E = set(order)
    X = E-B
    L = {x:{b for b in B if order.index(b)<order.index(x)} for x in X}
    # Public worst-order test only. The solver would never see T.
    T = {x:set(sorted(B-L[x],reverse=True)[:k]) for x in X}
    def rises(s,x):
        return rank(s | {x}) > rank(s)
    seq = [x for x in order if x in X]
    def width(i,s):
        if i == len(seq):
            return 0
        x = seq[i]
        v = width(i+1,s)
        q = s | L[x] | T[x]
        if rises(q,x):
            v = max(v, 1+width(i+1,q | {x}))
        return v
    d = width(0,set())
    # Each charged label survives even when tested against the other
    # charged labels, all their short lists and its own cheap rows.
    def simultaneous(U):
        rows = set().union(*(T[x] for x in U))
        return all(rises(rows | L[x] | (U - {x}), x) for x in U)
    subsets = [{x for j,x in enumerate(seq) if mask >> j & 1}
               for mask in range(1 << len(seq))]
    joint = max(len(U) for U in subsets if simultaneous(U))
    assert joint <= d
    def outside_wins(rows):
        free = [i for i in order if i not in rows and (i in B or T[i] <= rows)]
        return len(scan(rank, rows, free) & X)
    assert joint == max(outside_wins({b for j,b in enumerate(B) if m >> j & 1})
                        for m in range(1 << len(B)))
    misses = dict.fromkeys(X,0)
    charged = dict.fromkeys(X,0)
    for mask in range(1 << len(E)):
        sample = {i for i in E if mask >> i & 1}
        S = X & sample
        R = B & sample
        bad = {x for x in X if rises((sample-{x}) | L[x] | T[x],x)}
        paid = {x for x in bad & S if T[x] <= R}
        assert simultaneous(paid) and len(paid) <= joint
        for x in bad:
            misses[x] += 1
            charged[x] += x in paid
        eligible = X-S-bad
        found = set()
        for _ in range(k+1):
            frozen = R | S
            C = scan(rank, frozen, [b for b in order if b in B-R])
            omitted = B-R-C
            assert len(omitted) <= len(S)
            I = scan(rank, set(), sorted(frozen))
            F = I | C
            assert len(F) == rank(E)
            for x in eligible:
                if not T[x].isdisjoint(omitted):
                    continue
                expensive = {b for b in C-L[x] if rank((F-{b})|{x}) == len(F)}
                assert expensive <= T[x]
                found.add(x)
            R |= omitted
        assert eligible <= found
    for x in X:
        assert misses[x] == charged[x] * 2**(1+len(T[x]))
    return 2**len(E)


if __name__ == '__main__':
    rng = Random(7)
    total = 0
    for _ in range(40):
        r = rng.randint(2,4)
        cols = [1<<i for i in range(r)] + [rng.getrandbits(r) for i in range(4)]
        total += check(binary(cols),set(range(r)),rng.sample(range(r+4),r+4),rng.randrange(3))
    for k in range(3):
        total += check(vamos,{0,1,2,4},rng.sample(range(8),8),k)
    print(total, 'samples passed')
