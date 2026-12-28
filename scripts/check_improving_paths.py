"""Check alternating path covers and the binary one-forest reduction."""
from functools import lru_cache
from itertools import permutations
from random import Random


def coordinates(basis):
    # Inverse change of coordinates, built by extending the span by one row.
    table = {0: 0}
    for i, v in enumerate(basis):
        if v in table:
            return None
        table.update({x ^ v: mask | (1 << i) for x, mask in table.items()})
    return table


def greedy(order, columns):
    pivots = {}
    answer = set()
    for x in order:
        v = columns[x]
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                answer.add(x)
                break
            v ^= pivots[i]
    return answer


@lru_cache(maxsize=8192)
def matching(arcs):
    # arcs[x] is the bit mask of targets in the right copy.
    reachable = {0}
    for targets in arcs:
        reachable |= {s | (1 << i) for s in reachable
                      for i in range(targets.bit_length()) if targets >> i & 1 and not s >> i & 1}
    return max(s.bit_count() for s in reachable)


@lru_cache(maxsize=8192)
def hall(arcs):
    def cut(s):
        nbr = tuple(i for i, mask in enumerate(arcs) if mask & s)
        return s.bit_count() - len(nbr), s, nbr
    best = max(map(cut, range(1 << len(arcs))))
    assert best[0] == len(arcs) - matching(arcs)
    return best


def check(order, bases, coords, ignore):
    r = len(bases[0])
    pos = {x: i for i, x in enumerate(order)}
    union = [0] * (2*r)
    total = 0
    for j, rows in enumerate(bases):
        keys = bases[1-j]
        cols = coords[j]
        residual = {}
        for x in keys:
            late = [i for i, b in enumerate(rows) if cols[x] >> i & 1 and pos[x] < pos[b]]
            residual[x] = sum(1 << i for i in late)
            # Ignore up to two dearest improving endpoints of each key.
            late.sort(key=lambda i: pos[rows[i]], reverse=True)
            union[x] = sum(1 << rows[i] for i in late[ignore:])
        delta, s, nbr = hall(tuple(union[x] >> (j*r) for x in keys))
        total += delta
        bought = {keys[i] for i in nbr}
        # Contract the unselected rows by projecting onto s. In the filter
        # subtract earlier unit rows even if those units do not win.
        truth = greedy(order, [v & s for v in cols])
        reduced = [0 if x in bought else residual.get(x, v) & s
                   for x, v in enumerate(cols)]
        assert all(v.bit_count() <= 2 for v in reduced)
        keep = greedy(order, reduced) | bought
        assert truth <= keep and len(truth) == s.bit_count()
        assert len(keep) == s.bit_count() + len(bought)
        assert 2*len(truth) - len(keep) == delta
    # Every arc goes forwards, so a matching joins singleton paths without cycles.
    assert 2*r - matching(tuple(union)) == total


def main():
    rng = Random(357)
    for r in (3, 4):
        identity = tuple(1 << i for i in range(r))
        bases = (tuple(range(r)), tuple(range(r, 2*r)))
        count = cases = 0
        for a in permutations(range(1, 1 << r), r):
            inv = coordinates(a)
            if inv is None:
                continue
            count += 1
            cols = identity + a
            coords = (cols, tuple(inv[x] for x in cols))
            labels = range(2*r)
            orders = permutations(labels) if r == 3 else [rng.sample(labels, 2*r)]
            for order in orders:
                for ignore in range(3):
                    check(order, bases, coords, ignore)
                    cases += 1
        print(f'rank {r}: {count} matrices, {cases} path covers, {2*cases} projections')


if __name__ == '__main__':
    main()
