"""Exhaust all extensions of small comparison transcripts. See SWING.md."""
from collections import defaultdict
from itertools import combinations, permutations
from random import Random
from check_swing_geometry import check_geometry
from check_slot_transfer import check_slots


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def check(n, pred, rank):
    labels = tuple(1 << i for i in range(n))
    full = (1 << n) - 1
    masks = range(full + 1)
    members = [tuple(x for x in labels if u & x) for u in masks]
    ideals = [u for u in masks if all(pred[x] & ~u == 0 for x in members[u])]
    anti = [all(pred[x] & u == 0 for x in members[u]) for u in masks]
    best = [0] * len(masks)
    for i in ideals:
        for j in ideals:
            t = i & ~j
            if anti[t]:
                best[t] = max(best[t], rank[i]+rank[j]-rank[i & j]-rank[i | j])

    # Keep the actual exterior order and compare the two insertion slots.
    slots = defaultdict(dict)
    orders = []
    for order in permutations(labels):
        u = won = 0
        before = {}
        for x in order:
            if pred[x] & ~u:
                break
            before[x] = u
            if rank[u | x] > rank[u]:
                won |= x
            u |= x
        else:
            orders.append((order, before, won))
            for a in range(n):
                t = 0
                for b in range(a+1, n+1):
                    t |= order[b-1]
                    if not anti[t]:
                        break
                    d = slots[t]
                    key = order[:a] + order[b:]
                    d[key] = d.get(key, 0) | (1 if won & t == t else 2 if not won & t else 0)
    switches = {0} | {t for t, d in slots.items() if 3 in d.values()}
    for v in masks:
        assert max(best[t] for t in subsets(v)) == max(
            t.bit_count() for t in subsets(v) if t in switches)

    # Every compatible reference basis, every possible price prefix.
    closures = {}
    for basis in {won for _, _, won in orders}:
        q = pred.copy()
        arcs = {}
        for y in members[full ^ basis]:
            arcs[y] = sum(x for x in members[basis]
                          if rank[(basis ^ x) | y] == rank[full])
            q[y] |= arcs[y]
        for x in labels:
            for y in labels:
                if q[y] & x:
                    q[y] |= q[x]
        closures[basis] = q
        for prefix in ideals:
            active = 0
            for y in members[prefix & ~basis]:
                active |= arcs[y] & ~prefix
            deficit = rank[prefix] - (basis & prefix).bit_count()
            height = failed = consumed = 0
            while consumed != full:
                ready = sum(x for x in members[full ^ consumed]
                            if not (q[x] & ~consumed))
                assert ready
                layer = ready & ~active
                if not layer:
                    height += 1
                    layer = ready
                t = layer & basis & ~prefix
                context = consumed | prefix
                lost = 0
                for x in members[t]:
                    if rank[context | x] == rank[context]:
                        lost |= x
                    context |= x
                assert lost in switches and not (lost & ~active)
                assert lost.bit_count() == (rank[consumed | t] + rank[consumed | prefix]
                                            - rank[consumed] - rank[context])
                failed += lost.bit_count()
                consumed |= layer
            assert failed == deficit <= height * max(best)

    common = set()
    for basis, q in closures.items():
        for optimum, r in closures.items():
            for t in subsets(basis & ~optimum):
                if all((q[x] | r[x]) & t == 0 for x in members[t]):
                    common.add(t)
    assert common == switches

    for k in (1, 2):
        # Use only star comparisons, making the hard family potentially larger.
        stars = {x: [sum(c) for c in combinations(members[full ^ x], k)] for x in labels}
        outcomes = defaultdict(int)
        for order, before, won in orders:
            for x in labels:
                for t in stars[x]:
                    outcomes[x, t, before[x] & t] |= 1 if x & won else 2
        prefixes = defaultdict(set)
        for order, before, won in orders:
            hard = sum(x for x in labels if all(
                outcomes[x, t, before[x] & t] == 3 for t in stars[x]))
            for u in subsets(hard):
                prefixes[u].add(0)
                prefixes[u].update((before[x] & u) | x for x in members[u])
        clique = [all(sum(c) in switches for c in combinations(members[t], k+1))
                  for t in masks]
        for u, family in prefixes.items():
            shattered = {t for t in subsets(u)
                         if len({f & t for f in family}) == 1 << t.bit_count()}
            assert all(clique[t] for t in shattered)
            assert len(family) <= len(shattered) <= sum(clique[t] for t in subsets(u))
            if k == 1 and max(best) <= 1:
                assert len(family) == u.bit_count() + 1
    check_geometry(pred, rank, members, ideals, orders, switches)
    return len(orders), check_slots(pred, rank, members, orders, switches)


def main():
    rng = Random(7631)
    cases = total = slots = 0
    for n in range(3, 8):
        for i in range(32):
            pred = {}
            columns = {}
            for j in range(n):
                mask = 0
                for x in pred:
                    if rng.random() < (i // 2 % 8) / 10:
                        mask |= x | pred[x]
                pred[1 << j] = mask
                columns[1 << j] = rng.randrange(1 << ((n+1)//2))
            rank = []
            for u in range(1 << n):
                span = {0}
                for x, v in columns.items():
                    if x & u:
                        span |= {s ^ v for s in span}
                rank.append(len(span).bit_length()-1 if i % 2 else min(u.bit_count(), n//2))
            num, tests = check(n, pred, rank)
            total += num
            slots += tests
            cases += 1
    print(f'{cases} instances, {total} compatible orders, {slots} sorted subset cases checked')


if __name__ == '__main__':
    main()
