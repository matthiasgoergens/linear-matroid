"""Exhaustive four-home assignment check and a long-cycle obstruction."""
from itertools import permutations


def check():
    n = 4
    off = [(i, j) for i in range(n) for j in range(n) if i != j]
    cases = bad_total = 0
    for mask in range(1 << len(off)):
        adj = [1 << i for i in range(n)]
        for bit, (i, j) in enumerate(off):
            if mask >> bit & 1:
                adj[i] |= 1 << j
        nbr = [0]
        for s in range(1, 1 << n):
            bit = s & -s
            nbr.append(nbr[s ^ bit] | adj[bit.bit_length()-1])
        for s in range(1, 1 << n):
            req = [i for i in range(n) if s >> i & 1]
            c = len(req)
            # Every closed prefix of size j has expansion at most n-c.
            w = max(min(len_j, c-len_j) for j in range(1 << n)
                    if (len_j := j.bit_count()) <= c
                    and nbr[j].bit_count() <= len_j + n-c)
            possible = {}
            for perm in permutations(range(n), c):
                if all(adj[i] >> j & 1 for i, j in zip(req, perm)):
                    used = sum(1 << j for j in perm)
                    homes = sum(1 << j for i, j in zip(req, perm) if i == j)
                    possible[used] = possible.get(used, 0) | homes
            for used, homes in possible.items():
                bad = (s & used & ~homes).bit_count()
                assert bad <= 2*w, (adj, s, used, homes)
                cases += 1
                bad_total += bad
    print(cases, "feasible request/slot patterns,", bad_total, "blocked homes")


def cycles(d):
    # Row zero consists of loops. All remaining columns have capacity one.
    occupied = {}

    def augment(label, seen):
        side, i = label
        for j in (i, (i + side) % d):
            if j and j not in seen:
                seen.add(j)
                if j not in occupied or augment(occupied[j], seen):
                    occupied[j] = label
                    return True
        return False

    order = [p for i in range(d-1) for p in ((1, i), (-1, i+1))]
    order += [(1, d-1), (-1, 0)]
    global_basis = {p for p in order if augment(p, set())}
    local = {next(p for p in order if p[1] == i) for i in range(1, d)}
    assert global_basis == {(1, i) for i in range(d-1)}
    assert len(global_basis ^ local) == 2*d-2
    def price(side, i):
        return min(order.index((side, i)), order.index((side, (i-side) % d)))
    assert all(price(1, i) < price(-1, i) for i in range(1, d))


def prices():
    """All directed four-label lists and all orders, row capacities 1+1."""
    n = 4
    off = [(i, j) for i in range(n) for j in range(n) if i != j]
    cases = 0
    for mask in range(1 << len(off)):
        adj = [{i} for i in range(n)]
        for bit, (i, j) in enumerate(off):
            if mask >> bit & 1:
                adj[i].add(j)
        rows = [{j // 2 for j in a} for a in adj]
        for order in permutations(range(n)):
            x = order[0]
            y = next(z for z in order[1:] if len(rows[x] | rows[z]) == 2)
            reach = adj[x] | adj[y]
            for i in (0, 2):
                price = min((order.index(z), s)
                            for z in order for s in (i, i+1) if s in adj[z])
                assert price[1] in reach
                assert order[price[0]] in {x, y}
            cases += 1
    print(cases, "priced row systems checked")


if __name__ == "__main__":
    check()
    for d in range(2, 101):
        cycles(d)
    print("cycle obstruction verified through size 100")
    prices()
