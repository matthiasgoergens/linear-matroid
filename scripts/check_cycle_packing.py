"""Compare the row projection, cycle relaxation and all greedy orders on signed graphs."""
from random import Random


def rank(edges, erased=0, generic=False):
    # A left null vector has one free scale per balanced component.
    # Its relative values are a sign and a Laurent monomial in block-row scales.
    adj = {}
    for a, b, block, sign in edges:
        for u, v in [(a, b), (b, a)]:
            adj.setdefault(u, []).append((v, block, sign))
    seen = {}
    result = len(adj) - sum(erased >> u & 1 for u in adj)
    for root in adj:
        if root in seen:
            continue
        free = True
        seen[root] = (1, {})
        todo = [root]
        while todo:
            u = todo.pop()
            if erased >> u & 1:
                free = False
            for v, block, sign in adj[u]:
                s, powers = seen[u]
                p = powers.copy()
                if generic:
                    for key, delta in [((block, u), 1), ((block, v), -1)]:
                        p[key] = p.get(key, 0) + delta
                        if not p[key]:
                            del p[key]
                value = (s * sign, p)
                if v in seen:
                    if seen[v] != value:
                        free = False
                else:
                    seen[v] = value
                    todo.append(v)
        result -= free
    return result


def check(n, edges):
    blocks = set(e[2] for e in edges)
    gap, packing, rise = [], [], []
    cycles = []
    for mask in range(1 << len(edges)):
        sub = [e for i, e in enumerate(edges) if mask >> i & 1]
        tables = [[e for e in sub if e[2] == b] for b in blocks]
        r = rank(sub, generic=True)
        assert r == min(z.bit_count() + sum(rank(t, z) for t in tables)
                        for z in range(1 << n))
        gap.append(r - rank(sub))
        prev = [mask ^ (1 << i) for i in range(len(edges)) if mask >> i & 1]
        if gap[mask] and all(not gap[j] for j in prev):
            cycles.append((mask, set(x for e in sub for x in e[:2])))
        # A packing is either a single minimal witness or a disjoint union.
        best = max([packing[j] for j in prev], default=0)
        for c, vertices in cycles:
            if mask & c == c:
                rem = sum(1 << i for i, e in enumerate(edges)
                          if mask >> i & 1 and vertices.isdisjoint(e[:2]))
                best = max(best, 1 + packing[rem])
        packing.append(best)
        rise.append(max((rise[j] + max(0, gap[mask] - gap[j]) for j in prev), default=0))
        assert rise[-1] == best
    return packing[-1], gap[-1]


if __name__ == '__main__':
    rng = Random(401)
    cases = [[(a, b, i, 1) for i, (a, b) in enumerate(
        [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (2, 3)])]]
    for _ in range(120):
        cases.append([(a, b, rng.randrange(3), rng.choice([-1, 1]))
                      for a, b in (rng.sample(range(5), 2) for _ in range(7))])
    answers = [check(6 if i == 0 else 5, es) for i, es in enumerate(cases)]
    assert answers[0] == (2, 1)
    print(len(cases), 'graphs;', sum(k > g for k, g in answers), 'strict packing vs final gap')
