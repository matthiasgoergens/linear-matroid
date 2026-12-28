"""Two maximum forests for certified supports of row frequency at most two."""
from context_frame import adjacency, forest, path


def solve(rank, rows, supports, less, rng, trace=None):
    """Supports are minimal modulo certified predecessors. Rows form a basis."""
    # Simulate each row at the price of its cheapest singleton or itself.
    proxy = {b: b for b in rows}
    multiple = {}
    for x, support in supports.items():
        if len(support) == 1:
            b, = support
            if less(x, proxy[b]):
                proxy[b] = x
        elif support:
            multiple[x] = support
    key = lambda x: proxy.get(x, x)
    root = object()
    incident = {b: [] for b in rows}
    for x, support in multiple.items():
        for b in support:
            incident[b].append(x)
    edges = {x: (x, root) for x in multiple}
    for b, ends in incident.items():
        if len(ends) > 2:
            raise ValueError("row frequency exceeds two")
        if ends:
            edges[b] = (ends[0], ends[1] if len(ends) == 2 else root)
    heavier = lambda a, b: less(key(b), key(a))
    first = forest(edges, heavier, rng)
    adj = adjacency(edges, first)
    second = {e: edges[e] for e in first}
    for e in edges.keys() - first:
        a, b = edges[e]
        vertices, route = path(adj, a, b)
        if root in vertices:
            continue
        cycle = route | {e}
        if rank((rows - cycle) | vertices) == len(rows):
            second[e] = (a, root)
    rejected = forest(second, heavier, rng)
    answer = {key(x) for x in (rows | multiple.keys()) - rejected}
    if trace is not None:
        trace.update(first=first, second=second, rejected=(rows | supports.keys()) - answer)
    return answer
