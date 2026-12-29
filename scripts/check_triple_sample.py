"""Test transfer of a projected matching through independent endpoint samples."""
from collections import defaultdict
from random import Random


def matching(edges):
    """Maximum bipartite matching by augmenting paths, returned as (x,z) pairs."""
    adj = defaultdict(list)
    for x, z in edges:
        adj[x].append(z)
    mate = {}

    def augment(x, seen):
        for z in adj[x]:
            if z not in seen:
                seen.add(z)
                if z not in mate or augment(mate[z], seen):
                    mate[z] = x
                    return True
        return False

    for x in sorted(adj):
        augment(x, set())
    return [(x, z) for z, x in mate.items()]


def cut(pairs, I, J):
    # Pairs are sorted on x. The first k indices form the cheap prefix.
    return min(sum(x in I for x, z in pairs[k:]) +
               sum(z in J for x, z in pairs[:k]) for k in range(len(pairs)+1))


def triangles():
    checks = 0
    for r in range(7):
        pairs = [(i, i) for i in range(r)]
        subsets = [{i for i in range(r) if mask >> i & 1} for mask in range(1 << r)]
        for I in subsets:
            for J in subsets:
                got = matching((x, z) for x in I for z in J if x >= z)
                assert len(got) == cut(pairs, I, J)
                checks += 1
    return checks


def projections(rng):
    checks = 0
    for n in range(2, 11):
        def sample(p):
            return {x for x in range(n) if rng.random() < p}

        for _ in range(50):
            witness = {}
            for y in range(n):
                left, right = sample(.45), sample(.45)
                for x in left:
                    for z in right:
                        if x >= z:
                            witness.setdefault((x, z), y)
            groups = defaultdict(list)
            for x, z in sorted(matching(witness)):
                groups[witness[x, z]].append((x, z))
            for pairs in groups.values():
                for i, (_, z) in enumerate(pairs):
                    assert all((x, z) in witness for x, _ in pairs[i:])
            for _ in range(20):
                p = rng.random()
                I, J = sample(p), sample(p)
                lower = sum(cut(pairs, I, J) for pairs in groups.values())
                got = matching((x, z) for x, z in witness if x in I and z in J)
                assert len(got) >= lower
                checks += 1
    return checks


if __name__ == '__main__':
    print(dict(triangles=triangles(), projections=projections(Random(20261230))))
