"""Small exact counting checks for Sections 3 and 4 of SUBORDER_CUT.md."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import prod
from check_block_anchor import scan


def check_cut(rows):
    # For equally likely rows, 2^(N H) = N^N / product of cell sizes^size.
    # Verify the multiplicative form of the cut inequality with integers.
    n, r = len(rows), len(rows[0])

    def denom(mask):
        counts = Counter(tuple(x for x, bit in zip(row, mask) if bit)
                         for row in rows)
        return prod(v**v for v in counts.values())

    lhs = rhs = 1
    for mask in product((0, 1), repeat=r):
        base = denom(mask)
        lhs *= n**n
        rhs *= base
        for j, bit in enumerate(mask):
            if not bit:
                lhs *= denom(mask[:j]+(1,)+mask[j+1:])
                rhs *= base
    assert lhs >= rhs


def check_messages(cols):
    # Anchors 0,1. Heavy hits are promoted and sorted, but their
    # order isn't sent in the report. Each light group is a single gap.
    keys = tuple(range(2, len(cols)))
    types = {i: i % 3 for i in keys}  # designated heavy gap
    reports = []
    messages = defaultdict(dict)
    multi = defaultdict(set)
    for order in permutations(range(len(cols))):
        if order.index(0) > order.index(1):
            continue
        gap = {i: sum(order.index(a) < order.index(i) for a in (0, 1))
               for i in keys}
        row = tuple(gap[i] for i in keys)
        reports.append(row)
        points = [i for i in order if i not in gap or gap[i] == types[i]]
        left = {v: (points.index(v), 0, v) if v in points else
                (points.index(gap[v]-1) if gap[v] else -1, 1, v)
                for v in order}
        right = {v: (points.index(v), 0, v) if v in points else
                 (points.index(gap[v]) if gap[v] < 2 else len(points), -1, v)
                 for v in order}
        for direction, (base, alt) in enumerate(((left, right), (right, left))):
            basis = scan(cols, sorted(order, key=base.get))
            charged = []
            for v in keys:
                if v in points:
                    continue
                changed = dict(base)
                changed[v] = alt[v]
                if (v in basis) != (v in scan(cols, sorted(order, key=changed.get))):
                    charged.append(v)
            msg = (direction, tuple(sorted(basis)), tuple(charged))
            visible = tuple(gap[i] for i in keys if i not in charged)
            hidden = tuple(gap[i] for i in charged)
            assert messages[msg].setdefault(visible, hidden) == hidden
            multi[row].add(msg)
    check_cut(reports)
    # A single report vector can yield more than one message per direction.
    assert max(map(len, multi.values())) > 2
    return len(reports), sum(map(len, messages.values()))


if __name__ == '__main__':
    for words in product(range(1, 5), repeat=4):
        rows = [((x >> 1), x % 2, (x >> 1) ^ (x % 2))
                for x in range(4) for _ in range(words[x])]
        check_cut(rows)
    print('256 weighted parity laws')
    for cols in ((1, 2, 4, 3, 5, 6, 7), (1, 2, 3, 1, 2, 3, 1)):
        print('orders, message/visible pairs:', check_messages(cols))
