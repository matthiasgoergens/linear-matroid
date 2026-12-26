"""Check the outside-basis change in ROW_WINDOW.md on binary instances."""
from itertools import combinations
from random import Random
from rank_split import rank


def trial(rng):
    d = rng.randrange(3, 10)
    X, Y = set(range(d)), set(range(d, 2*d))
    v = [1 << i for i in range(d)] * 2
    for _ in range(rng.randint(1, 3*d)):
        i, j = rng.sample(sorted(Y), 2)
        v[i] ^= v[j]

    def r(a):
        return rank(v[i] for i in a)

    deps = {x: {y for y in Y if r(Y - {y} | {x}) == d} for x in X}
    q = {}
    while len(q) < 2*d:
        pool = [i for i in range(2*d) if i not in q and deps.get(i, set()) <= q.keys()]
        q[rng.choice(pool)] = len(q)
    comp = {i: i for i in q}
    for y in Y:
        for x in X:
            if q[y] < q[x] and v[y] & (1 << x):
                a, b = comp[x], comp[y]
                comp = {i: b if c == a else c for i, c in comp.items()}
    cut = rng.randrange(1, 2*d)
    early = {i for i in q if q[i] < cut}
    wrong = (X & early) | (Y - early)
    keep = set(comp.values())
    if rng.randrange(2):
        keep -= {comp[i] for i in wrong}
    take = {c for c in keep if rng.randrange(3)}
    w = {i for i in q if comp[i] in take}
    if not w or len(w) == 2*d:
        return (0, 0, 0, 0)
    f, h = X-w, Y-w
    k = h & early
    u, z = len(w & X & early), len((w & Y)-early)
    assert len(f) == len(h)
    assert r(k | w) <= len(k) + len(w & X) + u + z

    def scan(base, order):
        seen, ans = base.copy(), set()
        for x in order:
            if r(seen | {x}) > r(seen):
                ans.add(x)
            seen.add(x)
        return ans

    loss = 0
    for _ in range(6):
        order = rng.sample(sorted(w), len(w))
        loss = max(loss, len(scan(f, order) - scan(h, order)))
    assert loss <= 2*u + z
    if u+z == 0 and len(w) <= 10:
        for i in range(len(w)+1):
            for a in combinations(w, i):
                assert r(f.union(a)) == r(h.union(a))
        return (1, 0, 0, 1 << len(w))
    return (int(u+z == 0), int(u+z > 0), int(loss > 0), 0)


if __name__ == '__main__':
    rng = Random(4842)
    print('exact cuts, noisy cuts, observed transfers with loss, subset checks')
    print(*(sum(a) for a in zip(*(trial(rng) for _ in range(5000)))))
