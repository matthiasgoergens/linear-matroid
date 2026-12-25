"""Compare the two-choice update with direct contracted greedy on binary matrices."""
import random

def greedy(vectors, order, frozen):
    pivots = {}
    def take(x):
        v = vectors[x]
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                return True
            v ^= pivots[k]
        return False
    for b in frozen:
        assert take(b)
    return {x for x in order if take(x)}

def trial(cols, rank, order, H):
    B = set(range(rank))
    pos = {x:i for i,x in enumerate(order)}
    active = [x for x in order if x not in H]
    def F(S):
        return greedy(cols, active, B-S)
    def row(i):
        return [x for x in active if cols[x] & (1 << i)]
    rows = {i:row(i) for i in B}
    W = {r[0] for r in rows.values()}
    A, extras, rep = set(), set(), {}
    for w in W:
        group = [i for i,r in rows.items() if r[0] == w]
        if w in B:
            assert group == [w]
            A.add(w)
        else:
            a = max(group, key=lambda i: pos[rows[i][1]])
            rep[w] = a
            A.add(a)
            extras.add(rows[a][1])
    assert F(A) == W
    I, V = set(), W.copy()
    for i in B-A:
        # Fundamental cocircuit minimum at the pivoted basis.
        frozen = (B-A-{i}) | W
        z = min(greedy(cols, active, frozen), key=pos.get)
        assert F(A | {i}) == W | {z}
        w, second = rows[i][:2]
        a = rep[w]
        if second != rows[a][1]:
            assert F({i,a}) == {w,second}
        if second != rows[a][1] and second not in V:
            assert z == second
            I.add(i)
            V.add(z)
    assert F(A | I) == V
    assert all(set(r[:2]) <= V | extras for r in rows.values() if r[0] not in B)
    core = greedy(cols, [x for x in order if x in V | H], B-A-I)
    assert core == greedy(cols, order, B-A-I)
    assert core <= greedy(cols, order, set())
    return len(extras - V), len(V-W)

def tree_test():
    # Symmetric binary construction at t=1 with two identical
    # columns per block on each comparable node, and at most one
    # diagonal change per row. Test all suspensions at height one.
    r = 6
    cols = [1 << i for i in range(r)]
    cols += [sum(1 << j for j in range(r)
                 if (i//2 == j//2 or min(i,j)<2) and i != j) for i in range(r)]
    for mask in range(1 << r):
        H = {i+r for i in range(r) if mask >> i & 1}
        order = [i for i in range(r,2*r) if i not in H] + list(range(r))
        W = set().union(*(greedy(cols, order, set(range(r))-{j}) for j in range(r)))
        assert len(W) <= 2+12*len(H)

if __name__ == '__main__':
    rng = random.Random(4575)
    ghost = gain = 0
    for _ in range(20000):
        r = rng.randrange(1,10)
        cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(r)]
        order = rng.sample(range(2*r), 2*r)
        H = {j for j in range(r,2*r) if rng.randrange(5) == 0}
        a,b = trial(cols, r, order, H)
        ghost += bool(a)
        gain += bool(b)
    print('20000 trials, extra unpaid choices:',ghost,'additional nominees:',gain)
    tree_test()
