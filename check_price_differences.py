"""Exhaust the stopped-word forest code on oriented two-by-two graphs."""
from itertools import product


def forest(edges, key):
    owner = list(range(4))
    result = []
    for e in sorted(edges, key=lambda e: (key(e), e)):
        a, b = (owner[x] for x in e)
        if a != b:
            result.append(e)
            owner = [a if x == b else x for x in owner]
    return tuple(sorted(result))


def degrees(tree):
    return tuple(sum(i in e for e in tree) for i in range(4))


def extended(i, word):
    digits = [int(x) + 1 for x in word]
    digits.extend([0 if i < 2 else 3] * (2 - len(word)))
    return 8 * digits[0] + digits[1]


def check(edges, words, ranks, lookup):
    tree = forest(edges, lambda e: ranks[e[1]] - ranks[e[0]])
    # Greedy with edge ID tie-breaking gives the lexicographically
    # first minimum tree. Decode using only degrees and the graph.
    assert lookup[degrees(tree)] == tree
    children = {i: [] for i in range(4)}
    for u, v in tree:
        children[u].append(v)
        children[v].append(u)
    decoded = {}
    literals = 0
    for root in range(4):
        if root in decoded:
            continue
        stack = [(root, '', '')]
        while stack:
            x, parent, known = stack.pop()
            w = words[x]
            k = 0
            while k < min(len(parent), len(w)) and parent[k] == w[k]:
                k += 1
            suffix = w[k:]
            literals += len(suffix)
            decoded[x] = known[:len(w) - len(suffix)] + suffix
            stack.extend((y, w, decoded[x]) for y in children[x] if y not in decoded)
    assert tuple(decoded[i] for i in range(4)) == words
    total = 0
    for d in (1, 2):
        active = {x for x in range(4) if len(words[x]) >= d}
        inside = {e for e in edges if set(e) <= active and words[e[0]][:d] == words[e[1]][:d]}
        total += len(active) - len(forest(inside, lambda _: 0))
    assert literals == total


def subsets(items):
    for flags in product((0, 1), repeat=len(items)):
        yield tuple(x for x, keep in zip(items, flags) if keep)


def main():
    checked = 0
    for edges in subsets(tuple(product((0, 1), (2, 3)))):
        size = len(forest(edges, lambda _: 0))
        lookup = {}
        for candidate in sorted(subsets(edges)):
            if len(candidate) == size and candidate == forest(candidate, lambda _: 0):
                lookup.setdefault(degrees(candidate), candidate)
        for words in product(('', '0', '1', '00', '01', '10', '11'), repeat=4):
            ranks = [extended(i, w) for i, w in enumerate(words)]
            if all(ranks[u] <= ranks[v] for u, v in edges):
                check(edges, words, ranks, lookup)
                checked += 1
    print(f'{checked} monotone graph and word assignments verified')


if __name__ == '__main__':
    main()
