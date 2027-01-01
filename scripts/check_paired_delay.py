"""Check the two extrema, their common sample, and unknown-order substitution."""
from itertools import permutations, combinations
from random import Random

rng = Random(3597)


def basis(order, bags, col):
    result, span = set(), {0}
    for i in order:
        for x in bags[i]:
            if col[x] not in span:
                result.add(x)
                span |= {z ^ col[x] for z in span}
    return result


def check(m):
    keys = set(range(m))
    pred = []
    bags, col = [], []
    for i in range(m):
        down = {i}
        for j in range(i):
            if rng.random() < .22:
                down.update(pred[j])
        pred.append(down)
        start = len(col)
        col.extend(rng.randrange(1, 128) for _ in range(rng.randrange(1, 4)))
        bags.append(set(range(start, len(col))))
    after = [{j for j in keys if i in pred[j]} for i in keys]
    legal = [p for p in permutations(keys) if all(pred[i] <= set(p[:j+1]) for j,i in enumerate(p))]
    sol = {p:basis(p, [sorted(b) for b in bags], col) for p in legal}
    truth = sol[tuple(range(m))]
    topo = rng.choice(legal)
    forced = {i for i in keys if rng.random() < .13}
    free = keys-forced

    def ends(S):
        late = tuple(sorted(topo,key=lambda i:min(S & after[i], default=m)))
        early = tuple(sorted(topo,key=lambda i:max(S & pred[i], default=-1)))
        return sol[late], sol[early]

    mass = hits = samples = mixed = 0
    for k in range(len(free)+1):
        for sample in combinations(sorted(free),k):
            S = forced | set(sample)
            A, B = ends(S)
            U = set()
            for x in keys:
                # Inserting the queried key fixes it at its actual time.
                a,b = ends(S|{x})
                lo = (pred[x]-{x}).union(*(pred[j] for j in S if j<x))
                hi = keys - after[x] - set().union(*(after[j] for j in S if j>x))
                assert not (lo-hi)
                for earlier,ans in [(lo,a),(hi,b)]:
                    ordered = tuple(sorted(earlier))+(x,)
                    assert (basis(ordered,[sorted(g) for g in bags],col) & bags[x]) == (ans & bags[x])
                assert b & bags[x] <= truth & bags[x] <= a & bags[x]
                if (a-b) & bags[x]:
                    U.add(x)
                    mixed += int(len((a-b) & bags[x]) < len(bags[x]))
            assert U & S == {i for i in S if bags[i] & (A-B)}
            # Compare any completion with the same active order and fixed inactive bits.
            inactive = set().union(*(bags[i] for i in keys-U))
            for p,ans in sol.items():
                if [i for i in p if i in U] == sorted(U) and ans & inactive == truth & inactive:
                    assert ans == truth
            hits += len(U & set(sample))
            mass += len(U & free)
            samples += 1
    assert mass == 2*hits
    return samples, mixed


if __name__ == '__main__':
    results = [check(m) for m in range(1,8) for _ in range(32)]
    print("samples, partially ambiguous bundles:", *(sum(z) for z in zip(*results)))
