"""Check the weighted scan and the dyadic work charge on small graphs."""
from itertools import permutations
from collections import Counter


def check(weights):
    n = len(weights)
    tickets = [i for i, w in enumerate(weights) for _ in range(w)]
    h = (len(tickets) + max(weights) - 1) // max(weights)
    tapes = set(permutations(tickets))
    raw = [(i, j) for i in range(n) for j in range(i)]
    for mask in range(1 << len(raw)):
        edges = [(i, j) for k, (i, j) in enumerate(raw) if mask >> k & 1]
        adj = [set() for _ in range(n)]
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        flow = Counter()
        residual = Counter()
        work = victims = 0
        for tape in tapes:
            live = set(range(n))
            first = {x: tape.index(x)+1 for x in live}
            for t, x in enumerate(tape, 1):
                if t & (t-1) == 0:
                    work += sum(i in live and j in live and min(first[i], first[j]) < 2*t
                                for i, j in edges)
                if x in live:
                    for y in live & adj[x]:
                        flow[x, y] += 1
                        victims += 1
                    live -= adj[x] | {x}
                if t == h:
                    for i, j in edges:
                        if i in live and j in live:
                            residual[i, j] += 1
        assert work <= 3*victims
        for i, j in edges:
            assert weights[j]*flow[i, j] == weights[i]*flow[j, i]
            for x, y in [(i, j), (j, i)]:
                assert h*weights[x]*residual[i, j] <= len(tickets)*flow[x, y]
        opt = min(sum(w for i, w in enumerate(weights) if s >> i & 1)
                  for s in range(1 << n) if all((s >> i | s >> j) & 1 for i, j in edges))
        assert sum(weights[y]*count for (x, y), count in flow.items()) <= 2*opt*len(tapes)
    print(weights, 1 << len(raw), 'graphs x', len(tapes), 'ticket words passed')


if __name__ == '__main__':
    for w in [(1, 1, 2, 3), (1, 2, 2, 2), (1, 1, 1, 1, 2)]:
        check(w)
