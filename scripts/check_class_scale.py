"""Check every positive proxy on small binary instances and the
balanced example for the arbitrary-positive rule."""
from itertools import permutations, product
from random import Random
from check_gap_replay import span


def paint(nodes):
    out = {}
    for u in sorted(nodes, key=len):
        sub = [v for v in out if v < u]
        if not sub:
            out[u] = (0, min(u))
            continue
        kids = [v for v in sub if not any(v < z for z in sub)]
        top = sorted((out[v] for v in kids), reverse=True)
        high, point = top[0]
        out[u] = (high + int(len(top) > 1 and top[1][0] == high), point)
        assert 2**out[u][0] <= len(u)
    return out


def check(cols, r, order):
    before = {x: set(order[:order.index(x)]) for x in order}
    good = {x for x in order if cols[x] not in span(cols, before[x])}
    w = [x for x in order if x < r and x in good]
    free = set(order) - set(range(r))
    def key(x, t):
        a = cols[x]
        for i in w[:t]:
            a &= ~(1 << i)
        return a
    choices = []
    changed = 0
    for j in good & free:
        group = {x for x in free if key(x, len(w)) == key(j, len(w))}
        assert j == min(group, key=order.index)
        path = {x: [frozenset(z for z in group if key(z, t) == key(x, t))
                    for t in range(len(w)+1)] for x in group}
        data = paint(set().union(*path.values()))
        v = path[j][len(before[j].intersection(w))]
        colour = data[v][0]
        picks = set()
        for x in group:
            cutoff = max((t for t, u in enumerate(path[x]) if data[u][0] <= colour),
                         default=-1)
            if len(before[x].intersection(w)) <= cutoff:
                point = data[path[x][cutoff]][1]
                assert point in v
                picks.add(point)
                changed += int(point != j)
        assert len(picks) == 1
        choices.append(picks)
    for proxies in product(*choices):
        assert len(proxies) == r-len(w)
        for x in free:
            assert cols[x] in span(cols, set(proxies) | before[x].intersection(w))
    return changed


def balanced(h):
    # The row bits are consumed from least to most significant.
    nodes = {frozenset(range(k, k+2**a)) for a in range(h+1)
             for k in range(0, 2**h, 2**a)}
    for v in nodes:
        slot = {x: max((x ^ min(v)).bit_length(), len(v).bit_length()-1)
                for x in range(2**h)}
        order = []
        for i in range(h+1):
            order += [x+h+1 for x in slot if slot[x] == i]
            if i < h:
                order.append(i)
        order.append(h)
        cols = [1 << i for i in range(h+1)] + [2**h+x for x in slot]
        check(cols, h+1, order)
        for x in slot:
            for i in range(h+1):
                u = frozenset(y for y in slot if y >> i == x >> i)
                assert (slot[x] <= i) == (v <= u)


if __name__ == '__main__':
    count = changed = 0
    for extra in product(range(4), repeat=3):
        for order in permutations(range(5)):
            changed += check([1, 2, *extra], 2, order)
            count += 1
    rng = Random(920)
    for _ in range(1200):
        changed += check([1 << i for i in range(6)] + [rng.randrange(64) for i in range(9)],
                         6, rng.sample(range(15), 15))
        count += 1
    for h in range(1, 6):
        balanced(h)
    print(count, 'cases,', changed, 'hits using substitutes, balanced heights 1..5 passed')
