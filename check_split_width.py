"""Exhaust all prefix flags by DP on small represented and uniform instances."""
from random import Random

rng = Random(2179)


def binary(cols):
    def rank(s):
        pivots = {}
        for i, x in enumerate(cols):
            if s >> i & 1:
                while x and x.bit_length() in pivots:
                    x ^= pivots[x.bit_length()]
                if x:
                    pivots[x.bit_length()] = x
        return len(pivots)
    return [rank(s) for s in range(1 << len(cols))]


def tree(n):
    # Private labels may share vertices. Edge j leads from child j+1 to parent.
    k = rng.randint(2, min(n, 7))
    masks = [0]*k
    for x in range(n):
        masks[rng.randrange(k)] |= 1 << x
    parent = [rng.randrange(i) for i in range(1, k)]
    for e in reversed(range(k-1)):
        masks[parent[e]] |= masks[e+1]
    cuts = masks[1:]
    rng.shuffle(cuts)
    return cuts


def pins(r, edges):
    # Determine private labels and the full side of each incident edge.
    E = len(r)-1
    groups = [(E, [])]
    for i, a in enumerate(edges):
        b = E ^ a
        for j, (local, other) in enumerate(groups):
            if any(side & a and side & b for _, side in other):
                continue
            if (local | sum(s for _, s in other)) != E:
                continue
            lo = [(k,s) for k,s in other if not s & b]
            hi = [(k,s) for k,s in other if s & b]
            groups[j] = (local & a, lo + [(i,b)])
            groups.append((local & b, hi + [(i,a)]))
            break
        else:
            raise AssertionError("crossing cut")
    out = [[10**6]*len(r) for _ in range(2)]
    for bits in range(1 << len(edges)):
        table = out[bits >> (len(edges)-1)]
        forced = [(m,sum(s for k,s in others if bits >> k & 1))
                  for m, others in groups]
        for x in range(len(r)):
            val = sum(r[x & m | f] for m,f in forced) - r[E]*bits.bit_count()
            table[x] = min(table[x], val)
    return out


def check(r, edges):
    E = len(r)-1
    old = r
    budget = 0
    for i, a in enumerate(edges):
        b = E ^ a
        widths = [min(r[x & a]+r[x & b]-r[x],
                      r[x | a]+r[x | b]-r[x]-r[E]) for x in range(E+1)]
        w = max(widths)
        budget += w
        lo, hi = pins(r, edges[:i+1])
        new = list(map(min,lo,hi))
        assert new[0] == 0 and new[E] == r[E]
        assert max(v-u for v,u in zip(new,old)) <= w
        if not i:
            assert [v-u for v,u in zip(new,old)] == widths
        delta = [0]*(E+1)
        total = [0]*(E+1)
        for x in range(1,E+1):
            z = x
            while z:
                y = x ^ (z & -z)
                z &= z-1
                assert lo[x]-old[x] >= lo[y]-old[y]
                assert hi[x]-old[x] <= hi[y]-old[y]
                assert new[x]-new[y] in (0,1)
                for arr,base in [(delta,old),(total,r)]:
                    diff = (new[x]-base[x]) - (new[y]-base[y])
                    arr[x] = max(arr[x], arr[y] + abs(diff))
        assert delta[E] == 2*max(v-u for v,u in zip(new,old))
        assert total[E] <= 2*budget
        old = new


for case in range(600):
    n = rng.randrange(3,10)
    k = rng.randrange(1,n)
    r = binary([rng.randrange(1 << k) for _ in range(n)])
    if case % 3 == 0:
        r = [min(k,x.bit_count()) for x in range(1 << n)]
    elif case % 3 == 1:
        r = [min(v,max(1,k-1)) for v in r]
    check(r, tree(n))
print("600 trees, all subset chains")

# The original prefix peaks can all vanish even when the joint answer changes.
r = binary([5,3,3,7,5,1])
edges = [20,33]
prefixes = [(1 << i)-1 for i in range(7)]
for a in edges:
    lo,hi = pins(r,[a])
    assert all(min(lo[x],hi[x]) == r[x] for x in prefixes)
lo,hi = pins(r,edges)
assert [min(lo[x],hi[x])-r[x] for x in prefixes] == [0,0,0,1,0,0,0]
check(r,edges)
