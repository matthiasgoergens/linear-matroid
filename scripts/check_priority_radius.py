"""Exhaust the local priority lemma, including zero weights and subranges."""
from itertools import product


def check(weights):
    n = len(weights)
    prefix = [0]
    priority = []
    for w in weights:
        a = prefix[-1]
        prefix.append(a + w)
        priority.append(max((i & -i for i in range(a + 1, a + w + 1)), default=0))

    def root(a, b):
        return max(range(a, b), key=priority.__getitem__)

    # Recover local roots using only the global ordered tree.
    def tree(a, b):
        if a == b:
            return None
        i = root(a, b)
        return i, tree(a, i), tree(i + 1, b)

    shape = tree(0, n)

    def local(a, b):
        node = shape
        while True:
            i, left, right = node
            if a <= i < b:
                assert i == root(a, b)
                return i
            node = left if i >= b else right

    def descend(a, b, depth, total):
        if a == b:
            return 0
        weight = prefix[b] - prefix[a]
        if depth >= 2 and weight:
            assert (weight << (depth - 2)) < total
        i = local(a, b)
        return 1 + descend(a, i, depth + 1, total) + descend(i + 1, b, depth + 1, total)

    return sum(descend(a, b, 0, prefix[b] - prefix[a])
               for a in range(n) for b in range(a + 1, n + 1))


if __name__ == "__main__":
    print(sum(check(w) for w in product(range(5), repeat=6)), "local nodes checked")
    print(check([0, 2**18, 1, 0, 37, 2**16, 2, 3, 0]), "uneven local nodes checked")
