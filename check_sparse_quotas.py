"""Check sparse prefix witnesses. Sorting simulates median selection."""
from itertools import permutations, product
from random import Random


def solve(order, rows, centres=None, *, min_bill=0):
    pos = {x: i for i, x in enumerate(order)}
    ground = frozenset(order)
    budget = sum(min(len(s), len(ground - s)) for s, _ in rows)
    if centres is not None:
        budget = 2*sum(min(len(c), len(ground-c)) +
                       sum(len(rows[i][0] ^ c) for i in group)
                       for c, group in centres)
    bill = 0

    def visit(active, removed_winners):
        nonlocal bill
        bill += len(active)
        # Removed winners could be interspersed with active labels when
        # a split fixes winners early. Adjust every capacity for them.
        if not active:
            return frozenset()

        def cut(prefix):
            values = [k - len(s & removed_winners) + len(prefix - s)
                      for s, k in rows]
            best = min(values)
            return best, [s for (s, _), v in zip(rows, values) if v == best]

        if len(active) == 1:
            return active if cut(active)[0] else frozenset()
        left = frozenset(sorted(active, key=pos.get)[:len(active)//2])
        right = active - left
        _, masks = cut(left)
        unresolved = left.intersection(*masks)
        fixed = left - unresolved
        early = fixed | visit(unresolved, removed_winners | fixed)
        return early | visit(right.difference(*masks), removed_winners | early)

    answer = visit(ground, frozenset())
    assert min_bill <= bill <= 3*(len(order)+budget)
    return answer


def check(order, winners, rows):
    assert all(len(s & winners) <= k for s, k in rows)
    for i in range(len(order)+1):
        p = set(order[:i])
        assert min(k+len(p-s) for s, k in rows) == len(p & winners)
    assert solve(order, rows) == winners
    # Pick any subfamily witnessing all original prefixes in hindsight.
    ids = set()
    for i in range(len(order)+1):
        p = set(order[:i])
        ids.add(next(j for j, (s,k) in enumerate(rows)
                     if k+len(p-s) == len(p & winners)))
    assert solve(order, rows, [(rows[min(ids)][0], ids)]) == winners


def random_certificates(rng):
    for n in range(1, 80):
        order = rng.sample(range(n), n)
        for _ in range(8):
            winners = {x for x in order if rng.randrange(2)}
            rows = []
            for i in range(n+1):
                s = set(order[:i]) - winners
                s.update(x for x in order if (x in winners) == (x in order[:i])
                         and rng.randrange(2))
                rows.append((s, len(winners & s)))
            rng.shuffle(rows)
            check(order, winners, rows)


def rank(xs, vectors):
    pivots = {}
    for x in xs:
        v = vectors[x]
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def intervals(rng):
    # For each subset choose a covering interval, allowing overlaps.
    for n in range(1, 7):
        e = set(range(n))
        vectors = [rng.randrange(1 << (1+n//2)) for _ in e]
        cover = []
        for bits in product(range(2), repeat=n):
            f = {i for i in e if bits[i]}
            lo = {x for x in f if rng.randrange(2)}
            hi = f | {x for x in e if rng.randrange(2)}
            cover.append((lo, hi))
        for order in permutations(range(n)):
            def greedy(lo, hi):
                pool = set(lo)
                for x in order:
                    if x in hi-lo and rank(pool | {x}, vectors) > rank(pool, vectors):
                        pool.add(x)
                return pool-lo
            rows = [(hi-greedy(lo, hi), rank(lo, vectors)) for lo, hi in cover]
            check(order, greedy(set(), e), rows)


def dyadic(h):
    # Every split between blocks keeps both halves intact.
    g = 1 << h
    order = range(g*g)
    losers = set(range(g-1, g*g, g))
    rows = [(set(), 0), (set(order), g*g-g)]
    for c in range(1, g):
        width = c & -c
        left = set(range((c-width)*g, c*g)) - losers
        rows.append((left | {x for x in losers if x < c*g}, len(left)))
    assert solve(order, rows, min_bill=h*g*g) == set(order)-losers


if __name__ == '__main__':
    for h in range(1, 7):
        dyadic(h)
    rng = Random(6174)
    random_certificates(rng)
    intervals(rng)
    print('632 prefix certificates and 873 binary orders passed')
