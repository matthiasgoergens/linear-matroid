"""Maximum-rank universally safe laminar projection for a prescribed tree.

Nodes are numbered in postorder. Each is (direct labels, child indices).
Circuits are supplied as nonempty sets. No weight comparisons.
"""


def best(nodes, circuits):
    nodes = [(frozenset(items), tuple(children)) for items, children in nodes]
    circuits = list(map(frozenset, circuits))
    parent = {}
    path = {}
    for i, (items, children) in enumerate(nodes):
        for x in items:
            if x in path:
                raise ValueError('duplicate label')
            path[x] = [i]
        for j in children:
            if not 0 <= j < i or j in parent:
                raise ValueError('not a postordered tree')
            parent[j] = i
    if len(parent)+1 != len(nodes):
        raise ValueError('missing root or disconnected')
    for p in path.values():
        while p[-1] in parent:
            p.append(parent[p[-1]])
    if any(not c or not c.issubset(path) for c in circuits):
        raise ValueError('invalid circuit')
    loads = [(c, [len(c & xs) for xs, _ in nodes]) for c in circuits]

    def normalise(caps):
        q = []
        for i, (items, children) in enumerate(nodes):
            q.append(min(caps[i], len(items)+sum(q[j] for j in children)))
        for i in reversed(range(len(nodes)-1)):
            q[i] = min(q[i], q[parent[i]])
        return tuple(q)

    def failure(q):
        for c, counts in loads:
            flow = []
            for i, (_, children) in enumerate(nodes):
                flow.append(counts[i]+sum(min(q[j], flow[j]) for j in children))
            for x in c:
                if all(flow[i] <= q[i] for i in path[x]):
                    return [(i, flow[i]-1) for i in path[x]]
        return None

    answer = (0,)*len(nodes)
    todo = [normalise((len(path),)*len(nodes))]
    seen = set()
    while todo:
        q = todo.pop()
        if q in seen or q[-1] <= answer[-1]:
            continue
        seen.add(q)
        cuts = failure(q)
        if cuts is None:
            answer = q
        else:
            for i, upper in reversed(cuts):
                if upper >= 0:
                    todo.append(normalise(q[:i]+(upper,)+q[i+1:]))
    return answer
