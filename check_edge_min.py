"""Check simultaneous replacements on random nonuniform set families."""
from random import Random
from check_cyclic_split import subsets


def compress(family, pos):
    columns = {}
    for edge in family:
        for v in edge:
            columns.setdefault(edge-{v}, set()).add(v)
    remaining = dict(columns)
    reps = []
    while remaining:
        v = min(set().union(*remaining.values()), key=pos.get)
        reps.append(v)
        remaining = {t: c for t,c in remaining.items() if v not in c}
    assert reps == sorted({min(c, key=pos.get) for c in columns.values()}, key=pos.get)
    for edge in family:
        current = edge
        for v in edge-set(reps):
            tail = current-{v}
            u = min(columns[tail], key=pos.get)
            assert pos[u] < pos[v] and u in reps
            current = tail|{u}
            assert current in family
        assert current <= set(reps)
        assert all(a <= b for a,b in zip(sorted(map(pos.get,current)), sorted(map(pos.get,edge)), strict=True))
    return reps


if __name__ == '__main__':
    rng = Random(71)
    for _ in range(3000):
        n = rng.randrange(1, 10)
        order = rng.sample(range(n), n)
        pos = {v:i for i,v in enumerate(order)}
        rate = rng.random()**4
        family = {e for e in subsets(range(n)) if rng.random() < rate}
        reps = compress(family, pos)
        for i in range(n+1):
            cheap = set(order[:i])
            assert any(e <= cheap for e in family) == any(e <= cheap & set(reps) for e in family)
    print("3000 families, all cheap prefixes")
