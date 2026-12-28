"""Compare the release area bounds to all releases, with fixed tie breaks."""
from itertools import permutations
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_exchange_boundary import subsets


def check(order, layout, rank):
    E = frozenset(order)
    B = frozenset(scan(rank, frozenset(), layout))
    cuts = [frozenset(layout[:i]) for i in range(len(E))]
    def profile(G):
        return [len(A & B) - len(A & G) for A in cuts]

    def solve(S):
        return B-S | scan(rank, B-S, [x for x in order if x in S])

    profiles = [profile(solve(S)) for S in subsets(E)]
    w = list(map(max, zip(*profiles)))
    D = max(map(sum, profiles))
    previous = [0]*len(E)
    r = 1
    while True:
        current = []
        for i, A in enumerate(cuts):
            window = set(layout[max(0, i-r):i+r])
            current.append(profile(solve(window - (A ^ B)))[i])
        if r == 1:
            assert sum(current) <= D
        else:
            for j in range(2*r):
                assert (r//2) * sum(current[i]-previous[i]
                                     for i in range(j, len(E), 2*r)) <= D
        if r >= len(E):
            break
        previous = current
        r *= 2
    assert current == w

    cover = [0]*len(E)
    for j in range(1, len(order)):
        if order[j-1] in B or order[j] not in B:
            continue
        P = set(order[:j])
        C = (B & P) | scan(rank, B & P, [x for x in reversed(layout) if x in B ^ P])
        assert solve(C ^ B) == C
        cover = [a+b for a, b in zip(cover, profile(C))]
    assert all(a <= b for a, b in zip(w, cover))
    return sum(w), D


if __name__ == '__main__':
    rng = Random(318)
    cases = []
    for mask in range(64):
        columns = [1, 2, 4, mask & 7, mask >> 3]
        table = {a: len(greedy(columns, (), a)) for a in subsets(range(5))}
        for order in permutations(range(5)):
            cases.append(check(order, rng.sample(range(5), 5), table.__getitem__))
    for _ in range(200):
        cases.append(check(rng.sample(range(8), 8), rng.sample(range(8), 8), vamos))
    print(len(cases), 'cases. Largest observed W/D:', max(w/d for w,d in cases if d))
