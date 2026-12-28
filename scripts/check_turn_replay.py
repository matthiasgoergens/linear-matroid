"""Check aggregate prefix implications on all binary [I3 | A] presentations."""
from itertools import combinations_with_replacement
from collections import Counter
from check_date_frontier import possible


def rank(columns):
    basis = {}
    for x in columns:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def digraph(basis, bases):
    return {(x,y) for x in labels if basis >> x & 1
            for y in labels if not basis >> y & 1
            if basis ^ (1 << x) ^ (1 << y) in bases}


def closure(n, edges):
    a = [{i} for i in range(n)]
    for i,j in edges:
        a[i].add(j)
    for k in range(n):
        for row in a:
            if k in row:
                row.update(a[k])
    return {(i,j) for i,row in enumerate(a) for j in row}


labels = range(6)
G = 7


def exhaust():
    trials = joined = rematched = 0
    for mat in range(512):
        cols = [1,2,4] + [(mat >> i) & 7 for i in (0,3,6)]
        r = [rank(cols[i] for i in labels if s >> i & 1) for s in range(64)]
        bases = {s for s in range(64) if s.bit_count() == r[s] == 3}
        arcs = {b:digraph(b, bases) for b in bases}
        tight = [s for s in range(64) if (G & s).bit_count() == r[s]]
        for b,c in combinations_with_replacement(sorted(bases),2):
            z = [(b >> i & 1) + (c >> i & 1) for i in labels]
            cuts = [s for s in tight if sum(z[i] for i in labels if s >> i & 1) == 2*r[s]]
            rel = {(i,j) for i in labels for j in labels
                   if all(not (s >> j & 1) or s >> i & 1 for s in cuts)}
            assert rel == closure(6, arcs[G] | arcs[b] | arcs[c])
            trials += 1
            joined += bool(rel - closure(6, arcs[G] | arcs[b]) - closure(6, arcs[G] | arcs[c]))
            if len(cuts) <= 2:
                continue
            # Use an arbitrary common tight proper prefix as a hidden two-block plan.
            s = cuts[len(cuts)//2]
            date = [1 - (s >> i & 1) for i in labels]
            E = sorted((i,j) for i,j in rel if i != j and date[i] == date[j])[::3]
            U = possible(rel,(Counter(i for i,_ in E),Counter(j for _,j in E)))
            assert set(E) <= U
            assert all(date[i] == date[j] for i,j in U)
            rematched += bool(U-set(E))
    print(trials, 'pools,', joined, 'with new joint implications,', rematched, 'with alternate pairings')


def fan(k):
    # Spokes 0..k-1, then rim edges k..2k-2.
    cols = [1 << i for i in range(k)] + [3 << i for i in range(k-1)]
    shifted = list(range(k-1,2*k-1))
    assert rank(cols[i] for i in shifted) == k
    arcs = {(i+j,k+i) for i in range(k-1) for j in (0,1)}
    # Reversing each matched arrow is legal at the shifted basis.
    for i in range(k-1):
        assert rank(cols[j] for j in shifted+[i] if j != k+i) == k
    rel = closure(2*k-1, arcs | {(k+i,i) for i in range(k-1)})
    assert (2*k-2,k) in rel
    print(k, 'spokes, rim endpoint distance', 2*k-4, 'compresses to one step')


if __name__ == '__main__':
    exhaust()
    fan(128)
