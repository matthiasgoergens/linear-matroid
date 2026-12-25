"""Exhaust every simultaneous subset of moves on random small transcripts."""
from itertools import combinations, product
from random import Random
from check_range_cube import greedy


def depths(n):
    out = [None]*n

    def rec(l, r, h):
        if l >= r:
            return
        k = (l+r)//2
        out[k] = h
        rec(l, k, h+1)
        rec(k+1, r, h+1)

    rec(0, n, 0)
    return out


def test(rng, n, prob):
    items = list(range(n))  # hidden order
    pred = [set() for _ in items]
    for x, y in combinations(items, 2):
        if rng.random() < prob:
            pred[y].update(pred[x] | {x})
    anchors = [x for x in items if rng.randrange(4) == 0]
    rest = set(items) - set(anchors)
    heights = depths(len(anchors)+1)
    lower, upper, target, level = {}, {}, {}, {}
    # Randomise the priority among available labels for target tie breaks.
    tie = rng.sample(items, n)
    for x in sorted(rest):
        lower[x] = max([0]+[i+1 for i,z in enumerate(anchors) if z in pred[x]])
        upper[x] = min([len(anchors)]+[i for i,z in enumerate(anchors) if x in pred[z]])
        target[x] = min(range(lower[x], upper[x]+1), key=heights.__getitem__)
        level[x] = max([0]+[level[y]+1 for y in pred[x] & rest if target[x] == target[y]])
    a = [(sum(z < x for z in anchors), 2 if x in anchors else 1, x) for x in items]
    b = [(target[x], 0, level[x], tie[x]) if x in rest else a[x] for x in items]
    meet = [min(i,j) for i,j in zip(a,b)]
    cols = [rng.randrange(1 << (n//2)) for x in items]
    batches = changes = multigap = 0
    for start, sign in ((a, 1), (b, -1)):
        current = start[:]
        groups = {}
        for x in rest:
            if current[x] > meet[x]:
                groups.setdefault((sign*heights[target[x]],level[x]), []).append(x)
        for _, group in sorted(groups.items()):
            batches += 1
            multigap += len({target[x] for x in group}) > 1
            answers = {}
            for bits in product((0,1), repeat=len(group)):
                place = current[:]
                for bit,x in zip(bits, group):
                    if bit:
                        place[x] = meet[x]
                assert all(place[x] < place[y] for y in items for x in pred[y])
                order = sorted(items, key=place.__getitem__)
                assert [x for x in order if x in anchors] == anchors
                g = greedy(order, cols)
                mask = sum(bit << x for x,bit in zip(group,bits))
                for bit,x in zip(bits,group):
                    if bit:
                        diff = g & ~answers[mask ^ (1 << x)]
                        assert diff in (0,1 << x)
                answers[mask] = g
            last = sum(1 << x for x in group)
            w = answers[last] & ~answers[0]
            changes += w.bit_count()
            for mask, g in answers.items():
                assert g & w == mask & w
                if mask & ~w == 0:
                    assert g & ~answers[0] == mask
            for x in group:
                current[x] = meet[x]
        assert current == meet
    return batches, changes, multigap


if __name__ == '__main__':
    rng = Random(892)
    data = [test(rng, 10, rng.random()*.8) for _ in range(2000)]
    print('batches, gains, batches spanning multiple target gaps:', *map(sum,zip(*data)))
