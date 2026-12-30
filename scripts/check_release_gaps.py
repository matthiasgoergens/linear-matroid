"""Exact paths of gap scans, with overlapping supports and arbitrary skips
resolved correctly. No simulation of the comparison learner."""
from itertools import permutations, product
from check_release_screen import greedy, subsets


def check(cols, order, t, scan, groups):
    rows = frozenset(range(3))
    c = rows - t
    seeds = set()
    charges = 0
    for group in groups:
        local = greedy(cols, order, c, t | group) & group
        # Unit rows outside support are local coloops.
        support = {i for i in t if any(cols[x] >> i & 1 for x in group)}
        gaps = {len(support.intersection(order[:order.index(x)])) for x in local}
        chain = [x for x in order if x in support]
        h = set()
        for gap in sorted(gaps):
            before = set(chain[:gap])
            old = len(h)
            for y in scan:
                if y not in group or order.index(y) > order.index(chain[gap]):
                    continue
                if greedy(cols, order, c | before | h, {y}):
                    h.add(y)
            assert len(h) - old == sum(order.index(x) < order.index(chain[gap])
                                       for x in local) - old
        assert len(h) == len(local)
        charges += len(h)
        seeds.update(h)
    for y in scan:
        before = t.intersection(order[:order.index(y)])
        assert not greedy(cols, order, c | before | seeds, {y})
    assert len(greedy(cols, order, c, t | set(scan)) & t) >= len(t) - charges


if __name__ == '__main__':
    count = 0
    for extra in product(range(8), repeat=2):
        cols = (1, 2, 4) + extra
        for order in permutations(range(5)):
            for t in subsets(range(3)):
                for scan in [(3, 4), (4, 3)]:
                    for groups in [({3, 4},), ({3}, {4})]:
                        check(cols, order, t, scan, groups)
                        count += 1
    # Multiple gaps and groups competing over the same three rows.
    for order in permutations(range(7)):
        check((1, 2, 4, 7, 6, 5, 3), order, frozenset(range(3)),
              (6, 4, 3, 5), ({3, 4}, {5, 6}))
        count += 1
    print(count, 'gap scans passed')
