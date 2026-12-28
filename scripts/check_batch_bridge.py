"""Run greedy on all two-quota switch counts and enumerate balanced switch words."""
from itertools import combinations
from math import comb


def greedy(m, a, b):
    old = [(side, i) for i in range(m+1) for side in 'AB']
    switches = [(side, i) for i in range(m+1, 2*m+1) for side in 'AB']
    on = {z for z in switches if z[1] <= m + (a if z[0] == 'A' else b)}
    basis = set()
    used = dict(A=0, B=0)
    for z in sorted(on) + old + sorted(set(switches)-on):
        if len(basis) < 2*m+1 and used[z[0]] < m+1:
            basis.add(z)
            used[z[0]] += 1
    assert on <= basis and len(basis) == 2*m+1 and used['A'] == m+(a >= b)
    return basis


def check(m):
    states = {(a, b): greedy(m, a, b) for a in range(m+1) for b in range(m+1)}
    cost = {}
    for (a, b), start in states.items():
        for side in 'AB':
            nxt = (a+(side == 'A'), b+(side == 'B'))
            if nxt in states:
                end = states[nxt]
                assert len(start-end) == len(end-start) == 1
                assert next(iter(end-start))[0] == side
                cost[a, b, side] = next(iter(start-end))[0] != side

    def run(positions):
        a = b = splits = 0
        for i in range(2*m):
            side = 'A' if i in positions else 'B'
            splits += cost[a, b, side]
            a += side == 'A'
            b += side == 'B'
        return splits

    assert run(range(m)) == 0
    assert run(range(m, 2*m)) == 2
    total = sum(run(set(pos)) for pos in combinations(range(2*m), m))
    assert total == 4**m - comb(2*m, m)
    return comb(2*m, m)


if __name__ == '__main__':
    print(sum(check(m) for m in range(1, 11)), 'balanced switch words checked')
