"""Enumerate every pivot history on small matroids, including both polarities."""
from fractions import Fraction
from itertools import permutations, product
from check_rank_list import bits, small_matroids, subsets


def orientation(rank, basis, order):
    r = rank[-1]
    prefix = greedy = 0
    gaps = []
    cuts = []
    for x in order:
        if rank[prefix | x] > rank[prefix]:
            gaps.append(min(rank[prefix | e] - rank[prefix] for e in subsets(basis)
                            if e.bit_count() == rank[prefix]))
            cuts.append(prefix)
            greedy |= x
        prefix |= x
    pos = {x: i for i, x in enumerate(y for y in order if greedy & y)}

    def round_at(rows, fixed, active):
        assert not fixed & ~greedy
        assert rank[fixed | rows] == r == (fixed | rows).bit_count()
        groups = {}
        for b in bits(rows):
            hyperplane = (fixed | rows) ^ b
            x = next(y for y in order if rank[hyperplane | y] == r)
            assert active & x and greedy & x
            groups.setdefault(x, []).append(b)
        return groups

    def finish(path):
        for k, p in enumerate(cuts):
            later = sum(b for b, x in path if pos[x] >= k)
            assert rank[p | later] == r and later.bit_count() == r - k

    return greedy, sum(gaps), round_at, finish


def check(rank, basis, order):
    all_items = len(rank) - 1
    dual = [x.bit_count() + rank[all_items ^ x] - rank[-1] for x in range(len(rank))]
    refs = (basis, all_items ^ basis)
    copies = [orientation(rank, refs[0], order), orientation(dual, refs[1], order[::-1])]
    assert copies[0][0] ^ copies[1][0] == all_items
    paths = 0

    def visit(active, rows, fixed, history):
        nonlocal paths
        assert sum(r.bit_count() for r in rows) == active.bit_count()
        if not active:
            for c, path in zip(copies, history):
                c[3](path)
            paths += 1
            return Fraction(0)
        groups = [c[2](b, f, active) for c, b, f in zip(copies, rows, fixed)]
        nominees = [sum(g) for g in groups]
        assert not nominees[0] & nominees[1] and any(nominees)
        next_fixed = [f | u for f, u in zip(fixed, nominees)]
        outcomes = []
        for choices in product(*(product(*g.values()) for g in groups)):
            next_rows = [b ^ sum(d) for b, d in zip(rows, choices)]
            next_history = [p + list(zip(d, g)) for p, d, g in zip(history, choices, groups)]
            outcomes.append(visit(active ^ sum(nominees), next_rows, next_fixed, next_history))
        return active.bit_count() + sum(outcomes) / len(outcomes)

    mean = visit(all_items, refs, (0, 0), ([], []))
    assert mean <= len(order) + 16 * sum(c[1] for c in copies)
    return paths


if __name__ == '__main__':
    count = paths = 0
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for order in permutations(bits((1 << n) - 1)):
                        paths += check(rank, basis, order)
                        count += 1
    print(count, 'instances,', paths, 'joint histories')
