"""Independent tiny-instance checks of the nested quota scheduling theorem."""
from itertools import product, permutations
from random import Random


def binary(cols):
    def rank(mask):
        pivots = {}
        for i, v in enumerate(cols):
            if mask >> i & 1:
                while v:
                    j = v.bit_length()
                    if j not in pivots:
                        pivots[j] = v
                        break
                    v ^= pivots[j]
        return len(pivots)
    return [rank(i) for i in range(1 << len(cols))]


def minimum_chain(r, rows):
    # Dynamic programming over all possible chain endpoints.
    dp = {0: 0}
    for f in rows:
        dp = {a: min(t for b, t in dp.items() if b & ~a == 0)
              + r[a] + (f & ~a).bit_count() for a in range(len(r))}
    return min(dp.values())


def check(r, rows, up=None):
    jobs = [(i, 1 << x) for i, f in enumerate(rows)
            for x in range(len(r).bit_length()-1) if f >> x & 1]
    slots = range(len(rows))
    def eligible(i, j):
        return (j >= i) if up is None else j in up[i]

    # Largest number packed by placing each job separately.
    states = {(0,)*len(rows): ()}
    for i, x in jobs:
        nxt = {}
        for state, plan in states.items():
            nxt[state] = plan + (-1,)
            for j in slots:
                if eligible(i, j) and r[state[j] | x] > r[state[j]]:
                    a = state[:j] + (state[j] | x,) + state[j+1:]
                    nxt[a] = plan + (j,)
        states = nxt
    best = max(states, key=lambda t: sum(map(int.bit_count, t)))
    m = sum(map(int.bit_count, best))
    if up is None:
        assert m == minimum_chain(r, rows)
    # Allow all one-job swaps, preserving the slot and cardinality.
    work = [states[best]]
    seen = set(work)
    reached = set()
    while work:
        plan = work.pop()
        for a, (i, x) in enumerate(jobs):
            if plan[a] >= 0:
                continue
            reached.add(a)
            for b, j in enumerate(plan):
                if j < 0 or not eligible(i, j):
                    continue
                pool = [z for k, (_, z) in enumerate(jobs) if plan[k] == j and k != b]
                mask = x
                for z in pool:
                    mask |= z
                if r[mask] != len(pool)+1:
                    continue
                p = list(plan)
                p[a], p[b] = j, -1
                p = tuple(p)
                if p not in seen:
                    seen.add(p)
                    work.append(p)
    cost = 0
    cuts = []
    for i, f in enumerate(rows):
        cut = 0
        for j in reached:
            if eligible(jobs[j][0], i):
                cut |= jobs[j][1]
        assert all(not (cut & c and cut & ~c and c & ~cut) for c in cuts)
        cuts.append(cut)
        cost += r[cut] + (f & ~cut).bit_count()
    assert cost == m
    return m - sum(r[f] for f in rows)


def unrestricted(r, rows):
    # A maximal chain comes from one permutation of the ground labels.
    answer = []
    for perm in permutations(range(len(r).bit_length()-1)):
        a = 0
        chain = [a]
        for x in perm:
            a |= 1 << x
            chain.append(a)
        answer.append(sum(min(r[c]+(f & ~c).bit_count() for c in chain)-r[f]
                          for f in rows))
    assert min(answer) == min(check(r, p) for p in permutations(rows))


if __name__ == '__main__':
    for cols in ([1, 1, 2], [1, 2, 3], [0, 1, 1], [1, 2, 4]):
        r = binary(cols)
        for rows in product(range(8), repeat=3):
            check(r, rows)
    rng = Random(448)
    for _ in range(140):
        r = binary([rng.randrange(8) for _ in range(5)])
        unrestricted(r, rng.sample(range(32), 3))
    assert check(binary([1, 1, 2, 2]), [3, 12]) == 1
    print('2048 ordered triples, 140 unrestricted families and the two-pair example passed')
