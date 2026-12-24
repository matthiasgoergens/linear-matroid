"""Exhaustive check on small chain systems. Each claim is (chain, index) pairs."""
from itertools import permutations, product
from random import Random
from collections import Counter

rng = Random(912)
CHAINS = ((0, 1), (2, 3), (4, 5))
D = 2
# Smaller b makes skips easier to trigger in these tiny tests.
B = 2
S = 2**B


def label(p):
    return CHAINS[p[0]][p[1]]


def cross(t, u):
    return any(i == j and z <= y for i, y in t for j, z in u)


def queries(x, partial):
    choices = [i for i, chain in enumerate(CHAINS) if x not in chain]
    candidates = [tuple((i, j) for i, j in zip(choices, a) if j >= 0)
                  for a in product((-1, 0, 1), repeat=len(choices))]
    loss = rng.sample(candidates[1:], rng.randint(1, len(candidates)-1))
    win = [u for u in candidates if all(cross(t, u) for t in loss)]
    if partial:
        win = rng.sample(win, rng.randrange(len(win) + 1))
        loss = rng.sample(loss, rng.randrange(len(loss) + 1))
    return loss, win


def record(rank, families):
    result = []
    for x, pair in enumerate(families):
        options = []
        for sign, family in enumerate(pair):
            def cost(claim):
                return sum(1 << (5-rank[label(p)] if sign else rank[label(p)]) for p in claim)
            if family:
                a = min(family, key=cost)
                if all((rank[label(p)] > rank[x]) == sign for p in a):
                    options.append((sign, a))
        assert len(options) <= 1
        result.append(options[0] if options else (2, ()))
    return tuple(result)


def solve(rank, records, truth, stats):
    weights = dict.fromkeys(records, 1)
    start = len(weights)
    skips = blanks = fails = 0
    for x in range(6):
        while True:
            mass = sum(weights.values())
            by = Counter()
            for r, w in weights.items():
                by[r[x][0]] += w
            if S * (by[0] + by[1]) <= mass:
                # Scale all updated weights by S to stay integral.
                weights = {r: w if r[x][0] == 2 else w*S for r, w in weights.items()}
                skips += 1
                blanks += truth[x][0] == 2
                stats['skip'] += 1
                break
            sign = int(by[1] > by[0])
            def hit(r, p):
                return r[x][0] == sign and any(
                    i == p[0] and (j <= p[1] if sign else j >= p[1])
                    for i, j in r[x][1])
            tests = []
            for i in range(len(CHAINS)):
                for j in ((0, 1) if sign else (1, 0)):
                    p = (i, j)
                    if D * sum(w for r, w in weights.items() if hit(r, p)) >= by[sign]:
                        tests.append(p)
                        break
            assert len(tests) <= D*D
            for p in tests:
                if (rank[label(p)] > rank[x]) != sign:
                    weights = {r: w for r, w in weights.items() if not hit(r, p)}
                    assert truth in weights
                    assert 2*D*S*sum(weights.values()) <= (2*D*S-1)*mass
                    fails += 1
                    stats['fail'] += 1
                    break
            else:
                assert truth[x][0] in (sign, 2)
                stats['pass'] += 1
                break
            if truth[x][0] == 2:
                stats['blank failure'] += 1
    assert S**(skips-blanks) * (2*D*S)**fails <= start * 2**skips * (2*D*S-1)**fails


def main():
    ranks = [r for r in permutations(range(6)) if all(r[a] < r[b] for a, b in CHAINS)]
    stats = Counter()
    for i in range(60):
        families = [queries(x, i % 2) for x in range(6)]
        records = {r: record(r, families) for r in ranks}
        seen = {}
        for vec in records.values():
            signs = tuple(a for a, _ in vec)
            assert i % 2 or 2 not in signs
            hist = tuple(sorted((a, label(p)) for a, ts in vec for p in ts))
            assert seen.setdefault((signs, hist), vec) == vec
        menu = set(records.values())
        for r, vec in records.items():
            solve(r, menu, vec, stats)
    print(len(ranks)*60, 'runs', dict(stats))
    assert min(stats[k] for k in ('skip', 'pass', 'fail', 'blank failure')) > 0


if __name__ == '__main__':
    main()
