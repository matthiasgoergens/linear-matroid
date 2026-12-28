"""All 4-vertex directed networks and exit sets. Check the dual reduction
with a separate path enumeration. Also check the depth budget exactly."""
from fractions import Fraction
from itertools import combinations, permutations


def linkage(starts, exits, adj):
    # Each path reserves its own start before trying extensions.
    def route(remaining, free):
        if not remaining:
            return True
        x = min(remaining)
        def visit(v, unused):
            if v in exits:
                return route(remaining-{x}, unused)
            return any(visit(z, unused-{z}) for z in adj[v] & unused)
        return visit(x, free)
    return route(starts, set(adj)-starts)


def test():
    vs = set(range(4))
    arcs = list(permutations(range(4), 2))
    count = 0
    for mask in range(1 << len(arcs)):
        adj = {v: set() for v in vs}
        for i,(x,y) in enumerate(arcs):
            if mask >> i & 1:
                adj[x].add(y)
        for k in range(5):
            for end in combinations(vs,k):
                jobs = sorted(vs-set(end))
                choices = [adj[v] | {v} for v in jobs]
                for start in combinations(vs,k):
                    match = any(all(y in a for y,a in zip(p,choices))
                                for p in permutations(vs-set(start)))
                    assert match == linkage(set(start),set(end),adj)
                    count += 1
    for d in range(128):
        p = Fraction(1,2**(2*d+3))
        t = 2**((d+3)**2)
        s = Fraction(1,2**(d*d))
        goal = Fraction(1,2**((d+1)**2))
        assert 2*p*s + 2*4**d/(p*t) == goal*Fraction(9,16)
        assert s*t/2**(7*(d+3)) == Fraction(1,2**(d+12))
    print(count, 'linkage tests, 128 exact depth checks')


if __name__ == '__main__':
    test()
