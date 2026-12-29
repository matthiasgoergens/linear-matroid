"""Small binary checks for the ordered release learner's path invariants."""
from itertools import permutations, product
from check_release_screen import greedy, subsets


def check(cols, order, scan, rows):
    outsider = frozenset(scan)
    keys = rows | outsider
    for t in subsets(rows):
        c = rows - t
        prefixes = {y: t.intersection(order[:order.index(y)]) for y in scan}
        for decisions in product((0, 1, 2), repeat=len(scan)):
            # 0 is tested. 1 and 2 skip and guess no or yes.
            h, u, seen = set(), set(), set()
            for y, decision in zip(scan, decisions):
                yes = greedy(cols, order, c | h | prefixes[y], {y})
                seen.add(y)
                if decision:
                    u.add(y)
                if decision == 2 and not greedy(cols, order, c | h, {y}):
                    break  # blank
                if decision == 2 or (not decision and yes):
                    if not u:
                        assert y in greedy(cols, order, set(), rows | seen)
                    h.add(y)
            else:
                projected = greedy(cols, order, c | h, t)
                assert len(projected) == len(t) - len(h)
                assert projected <= greedy(cols, order, set(), keys - u)
                assert len(projected - greedy(cols, order, set(), keys)) <= len(u)


def stages(s):
    rows = frozenset(range(s))
    cols = [1 << i for i in range(s)] + [(1 << s) - (1 << i) for i in range(s)]
    order = [x for i in range(s) for x in (s+i, i)]
    for scan in permutations(range(s, 2*s)):
        for t in subsets(rows):
            if not t:
                continue
            h = set()
            for y in scan:
                earlier = t.intersection(order[:order.index(y)])
                if greedy(cols, order, (rows-t) | h | earlier, {y}):
                    h.add(y)
            if scan[0] == 2*s-1 and list(scan) == sorted(scan, reverse=True):
                assert len(h) == len(t)
            seed = next(y for y in scan if y-s <= min(t))
            assert seed in h
            for y in scan:
                earlier = t.intersection(order[:order.index(y)])
                assert not greedy(cols, order, (rows-t) | {seed} | earlier, {y})


if __name__ == '__main__':
    count = 0
    for extra in product(range(4), repeat=2):
        for order in permutations(range(4)):
            for scan in permutations((2, 3)):
                check((1, 2)+extra, order, scan, frozenset((0, 1)))
                count += 1
    for s in range(1, 6):
        stages(s)
    print(count, "representation/order/scan triples and suffix scans through five stages passed")
