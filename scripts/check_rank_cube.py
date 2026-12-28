"""Small hidden cubes with prescribed subtree ranks. Check by matching.

Use heap indices 1,...,2n-1 for tree nodes. Each label is an index into
a list of options. Every shared slot is named after a witness private pair.
"""
from collections import defaultdict


def match(labels, options):
    """Greedy in the given order, returning the accepted labels."""
    owner = {}

    def augment(x, seen):
        for slot in options[x]:
            if slot not in seen:
                seen.add(slot)
                if slot not in owner or augment(owner[slot], seen):
                    owner[slot] = x
                    return True
        return False

    return {x for x in labels if augment(x, set())}


def trial(H, h, t, K, phase=0):
    assert h % 2 == 0 and K > h*t
    n, q = 1 << H, h//2
    period = 2*h*t
    starts = range(phase, H-period+1, period)
    active = {j: a for a in starts for j in range(a+h*t, a+period)}

    def leaves(u):
        size = n >> (u.bit_length()-1)
        return range(u*size-n, (u+1)*size-n)

    def deficit(d):
        return max([0]+[min(d-a, a+period-d) for a in starts])

    # Keep a list per leaf. Removing a tail slot identifies it with a
    # sibling's head, preserving distinctness within each child subtree.
    live = [[] for _ in range(n)]
    shared = {}
    redirect = {}
    for d in reversed(range(H+1)):
        want = (K-deficit(d))*q
        for x in range(n):
            if d in active:
                sibling = x ^ (1 << (H-1-d))
                assert len(live[x]) == want+q and want >= q
                for i, slot in enumerate(live[x][want:]):
                    redirect[slot] = live[sibling][i]
                del live[x][want:]
            else:
                width = (K if d == H else 1)*q
                fresh = len(live[x]) < want
                for i in range(width):
                    e = (d, x, i)
                    if fresh:
                        live[x].append(e)
                    shared[e] = e if fresh else live[x][i]
            assert len(live[x]) == want

    options = []
    sources = defaultdict(list)
    targets = defaultdict(list)
    base = set()

    def label(group, choices, in_base):
        if in_base:
            base.add(len(options))
        group.append(len(options))
        options.append(choices)

    for u in range(1, 2*n):
        j = u.bit_length()-1
        if j in active:
            a = active[j]
            splits = [a+k*t+(j-a-h*t) % t for k in range(h)]
            for x in leaves(u):
                incident = []
                for d in splits:
                    y = x ^ (1 << (H-1-d))
                    incident.append(('cube', j, min(x, y), max(x, y)))
                for _ in range(q):
                    label(sources[n+x], incident, True)
                    label(targets[u], incident, False)
        else:
            for x in leaves(u):
                for i in range((K if j == H else 1)*q):
                    e = (j, x, i)
                    v = shared[e]
                    while v in redirect:
                        v = redirect[v]
                    label(sources[n+x], [('private', e)], True)
                    label(targets[u], [('private', e), ('shared', v)], False)
    for x in range(n):
        for e in live[x]:
            assert e[1] == x and shared[e] == e and e not in redirect
            label(sources[n+x], [('private', e)], False)
            label(targets[1], [('shared', e)], True)

    quota = (H+2*K)*q
    assert all(len(sources[n+x]) == quota for x in range(n))
    assert len(options) == 2*len(base) == 2*quota*n
    other = set(range(len(options)))-base
    assert match(base, options) == base
    assert match(other, options) == other
    source_set = {x for group in sources.values() for x in group}
    subtree = {}
    for u in reversed(range(1, 2*n)):
        subtree[u] = (sources[u] + targets[u] + subtree.get(2*u, [])
                      + subtree.get(2*u+1, []))
        seen = {slot for y in subtree[u] for slot in options[y] if slot[0] == 'shared'}
        assert len(seen) == (K-deficit(u.bit_length()-1))*q*len(leaves(u))
        assert len(match((x for x in subtree[u] if x in source_set), options)) == (H+K)*q*len(leaves(u))
        assert len(match(subtree[u], options)) == quota*len(leaves(u))

    # Lexicographic chunks. All staggerings use the same parity bit.
    def priority(x):
        key = [x >> (H-phase)]
        for a in starts:
            chunk = (x >> (H-a-period)) % (1 << period)
            key.extend([(chunk >> (h*t)).bit_count() % 2, chunk])
        return key + [x]

    order = []
    remaining = {u: len(leaves(u)) for u in targets}
    for x in sorted(range(n), key=priority):
        u = n+x
        order.extend(sources[u])
        while u:
            remaining[u] -= 1
            if not remaining[u]:
                order.extend(targets[u])
            u //= 2
    assert sorted(order) == list(range(len(options)))
    won = match(order, options)
    score = sum(y in won for group in targets.values() for y in group)
    assert score == K*q*n + len(active)*q*n//2
    print((H, h, t, K, phase), len(options), 'labels,', 2*n-1, 'quotas,', score, 'target wins')


if __name__ == '__main__':
    trial(4, 2, 1, 3)
    trial(6, 2, 1, 4, phase=1)
    trial(8, 2, 1, 5)
    trial(8, 2, 2, 5)
    trial(8, 4, 1, 5)
