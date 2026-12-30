"""Check both binary bases and every shift contraction in small dimensions."""
from itertools import product


def rank(columns):
    pivots = {}
    for col in columns:
        while col:
            i = col.bit_length() - 1
            if i not in pivots:
                pivots[i] = col
                break
            col ^= pivots[i]
    return len(pivots)


def dot(s, i):
    return sum(x*y for x, y in zip(s, i)) % 3


def columns(k):
    group = list(product(range(3), repeat=k))
    r = len(group)
    labels = [(i, b) for i in group for b in range(2)]
    left = {label: 1 << j for j, label in enumerate(labels)}
    right = {label: x << (2*r) for label, x in left.items()}
    mates = {label: x << (4*r) for label, x in left.items()}

    def character(s, exponent):
        # Two bits per field element in basis (1,t), with t² = 1+t.
        return sum((1, 2, 3)[(dot(s, i) + exponent) % 3] << (2*j)
                   for j, i in enumerate(group))

    selectors = {}
    for s, b in labels:
        for a in range(3):
            col = character(s, b) | (character(s, a+b) << (2*r))
            if a == 2:
                col |= mates[s, b]
            selectors[s, b, a] = col
    return group, labels, left, right, mates, selectors


def check(k):
    group, labels, left, right, mates, selectors = columns(k)
    r = len(group)
    assert rank([*left.values(), *right.values(), *mates.values()]) == 6*r
    assert rank(selectors.values()) == 6*r

    for d in group:
        early = list(mates.values())
        early.extend(selectors[s, b, -dot(s, d) % 3] for s, b in labels)
        assert rank(early) == 4*r
        assert rank([*early, *left.values()]) == 6*r
        for i, b in labels:
            j = tuple((x+y) % 3 for x, y in zip(i, d))
            assert rank([*early, left[i, b] ^ right[j, b]]) == 4*r
    print(f"k={k}: checked both bases and {r} shifts with {2*r} pairs each")


if __name__ == "__main__":
    for k in (1, 2, 3):
        check(k)
