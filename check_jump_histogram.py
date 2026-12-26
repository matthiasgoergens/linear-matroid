"""Small exhaustive order checks for joint credits and local conflict lists."""
from itertools import permutations, combinations
from random import Random
from check_batch_updates import binary_bases


def jumps(row, order):
    return tuple(x for i, x in enumerate(order)
                 if any(x in s and s.isdisjoint(order[:i]) for s in row))


def check(rows, n):
    seen = {}
    for order in permutations(range(n)):
        answers = tuple(jumps(row, order) for row in rows)
        q = sum(len(w)**2 for w in answers)
        s = max(1, (q+n-1)//n)
        hints = tuple(len(w)//s for w in answers)
        assert sum(hints) <= n
        credit = [0]*n
        for w, h in zip(answers, hints):
            for i, x in enumerate(w):
                credit[x] += (h+1)*s-i
        assert sum(credit) <= q*(s+1)
        code = (s, hints, tuple(credit))
        assert seen.setdefault(code, answers) == answers


def local(rng, n):
    E = range(n)
    weights = rng.sample(list(E), n)
    bases = binary_bases([rng.randrange(1 << (n//2)) for _ in E])
    # Sampled labels and a preliminary set of correct inequalities.
    S = set(rng.sample(list(E), rng.randrange(1, n)))
    known = {(x,y) for x in E for y in E
             if weights[x] < weights[y] and rng.random() < .12}
    arcs = {A: {(x,y) for x in A for y in E if y not in A
                and (A-{x})|{y} in bases} for A in bases}
    live = [A for A in bases if all((y,x) not in known and
            (x not in S or y not in S or weights[x]<weights[y]) for x,y in arcs[A])]
    counts = {pair: 0 for pair in combinations(live,2)}
    for x in set(E)-S:
        def ends(edges):
            return (max((weights[z] for z in S if (z,x) in edges), default=-1),
                    min((weights[z] for z in S if (x,z) in edges), default=n))
        floor, ceiling = ends(known)
        bounds = {}
        for A in live:
            lo, hi = ends(arcs[A]-known)
            bounds[A] = max(floor,lo), min(ceiling,hi)
        for pair in counts:
            a,b = pair
            if max(bounds[a][0],bounds[b][0]) >= min(bounds[a][1],bounds[b][1]):
                counts[pair] += 1
    for (a,b), value in counts.items():
        assert value >= len(S & (a^b))
    return len(counts)


if __name__ == '__main__':
    rng = Random(407)
    for _ in range(30):
        check([[set(rng.sample(range(6),rng.randint(1,6))) for _ in range(6)]
               for _ in range(8)],6)
    print('21600 order checks and', sum(local(rng,8) for _ in range(800)), 'candidate pairs passed')
