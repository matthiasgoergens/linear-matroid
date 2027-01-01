"""Check active paths and hindsight groups on shared quota circuits."""
from collections import Counter, defaultdict
from itertools import permutations

from check_layer_walk import bits, families


def check(bases, order, mode):
    g = max(bases, key=lambda b: tuple(bool(b & x) for x in order))
    pos = {x: i+1 for i, x in enumerate(order)}
    masks = range(1, 16)
    rank = [max((z & b).bit_count() for b in bases) for z in range(16)]
    # All immediate subsets feed each nonsingleton. Quotas either on
    # every node, on flats, or just on circuits. Signed nodes index the two copies.
    rows = {z for z in masks if mode == "all" or
            (rank[z] == z.bit_count()-1 and all(rank[z ^ x] == rank[z] for x in bits(z)))}
    if mode == "flats":
        rows = {z for z in masks if all(rank[z | x] > rank[z] for x in bits(15 ^ z))}
    tight = [z for z in rows if (z & g).bit_count() == rank[z]]
    prev, active = defaultdict(list), defaultdict(list)
    for z in masks:
        if z in rows:
            prev[-z].append(z)
        if z.bit_count() > 1:
            for x in bits(z):
                prev[z].append(z ^ x)
                prev[-(z ^ x)].append(-z)
            active[z] = prev[z]
    for z in masks:
        options = [r for r in tight if z & r == z]
        if options:
            r = min(options, key=lambda r: (max((pos[x] for x in bits(g & r)), default=0), r))
            active[-z] = [z if r == z else -(z | next(bits(r ^ z)))]
            assert active[-z][0] in prev[-z]

    def search(graph, y, hubs):
        stack = [(-y, ())]
        seen = {}
        while stack:
            z, path = stack.pop()
            if z in seen:
                continue
            seen[z] = path + (z,)
            if z not in hubs:
                stack.extend((p, seen[z]) for p in graph[z])
        return seen

    paths = {y: search(active, y, set()) for y in bits(15 ^ g)}
    exchange = {y: {x for x in bits(g) if (g ^ x ^ y) in bases} for y in paths}
    for y in paths:
        assert exchange[y] <= paths[y].keys()
        assert all(pos[x] < pos[y] for x in bits(g) if x in paths[y])

    count = Counter(orders=1)
    choices = [{v for v in prev if len(prev[v]) > threshold} for threshold in range(5)]
    choices.append({z for z in masks if z.bit_count() > 1})
    choices.extend({v} for v in prev)
    for hubs in choices:
        seen = {y: search(prev, y, hubs) for y in order}
        direct = {y: set(bits(15)) & seen[y].keys() for y in order}
        chunk = {}
        for h in hubs:
            fellow = sorted(y for y in order if h in seen[y])
            for i, y in enumerate(fellow):
                chunk[h, y] = i // 2
                direct[y].update(fellow[(i//2)*2:(i//2)*2+2])
        groups = defaultdict(list)
        for y in paths:
            outside = exchange[y] - direct[y]
            if outside:
                a = max(outside, key=pos.get)
                h = next(v for v in paths[y][a] if v in hubs)
                groups[h, chunk[h, y]].append(y)
        for ys in groups.values():
            count['shared'] += len(ys) > 1
            for y in ys:
                assert set(ys) <= direct[y]
                assert all(pos[b] < pos[z] for b in exchange[y] - direct[y] for z in ys)
        count['hub tests'] += 1
    return count


if __name__ == '__main__':
    total = Counter()
    for bases in families(4):
        for order in permutations(bits(15)):
            for mode in ("circuits", "all", "flats"):
                total.update(check(bases, order, mode))
    print(dict(total))
    assert total['shared']
