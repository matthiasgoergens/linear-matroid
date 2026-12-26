"""Exhaust fair half-samples of small capacitated linkage instances.

Labels are indexed from cheapest to dearest. The rank oracle enumerates
cuts, independently of the path search used to charge sampling errors.
Vertex 0 is the common sink. None denotes an uncapacitated arc.
"""
from functools import cache
from random import Random


def oracle(starts, arcs, capacities):
    # Source arcs of capacity one go to the starts of the queried labels.
    # Only nondominated cuts with the same set of covered labels matter.
    cuts = {}
    top = max(max(starts), max((max(e) for e in arcs), default=0))
    for side in range(0, 1 << (top + 1), 2):
        crossing = [c for (u, v), c in zip(arcs, capacities)
                    if side >> u & 1 and not side >> v & 1]
        if None in crossing:
            continue
        outside = sum(1 << i for i, u in enumerate(starts) if not side >> u & 1)
        cuts[outside] = min(cuts.get(outside, len(starts)), sum(crossing))

    @cache
    def rank(labels):
        return min((labels & outside).bit_count() + c for outside, c in cuts.items())

    def predict(sample):
        out = 0
        for i in range(len(starts)):
            bit = 1 << i
            cheaper = sample & (bit - 1)
            if rank(cheaper | bit) > rank(cheaper):
                out |= bit
        return out

    return predict


def route(starts, arcs, capacities, basis):
    """Return, for each arc, the mask of winners routed through it."""
    users = [0] * len(arcs)

    def paths(todo, u, visited, bit):
        if u == 0:
            if not todo:
                return True
            i = todo.bit_length() - 1
            return paths(todo ^ (1 << i), starts[i], 0, 1 << i)
        visited |= 1 << u
        for j, (a, b) in enumerate(arcs):
            if a != u or visited >> b & 1:
                continue
            if users[j].bit_count() == capacities[j]:
                continue
            users[j] |= bit
            if paths(todo, b, visited, bit):
                return True
            users[j] ^= bit
        return False

    assert paths(basis, 0, 0, 0)
    return users


def check(starts, arcs, capacities):
    full = (1 << len(starts)) - 1
    basis = oracle(starts, arcs, capacities)(full)
    users = route(starts, arcs, capacities, basis)
    half = [None if c is None else c // 2 for c in capacities]
    predict = oracle(starts, arcs, half)
    errors = [0] * len(starts)
    sample_errors = [0] * len(starts)
    for sample in range(full + 1):
        delta = predict(sample) ^ basis
        for i in range(len(starts)):
            errors[i] += (delta >> i) & 1
            sample_errors[i] += ((delta & sample) >> i) & 1
        miss = (delta & sample).bit_count()
        ideal = [None if c is None else
                 (mask & sample).bit_count() + (c - mask.bit_count()) // 2
                 for c, mask in zip(capacities, users)]
        assert oracle(starts, arcs, ideal)(sample) & sample == basis & sample
        charge = sum(abs(c - h) for c, h in zip(ideal, half) if c is not None)
        assert miss <= 2 * charge
        clamped = []
        for c, mask in zip(capacities, users):
            x = (mask & sample).bit_count()
            clamped.append(None if c is None else
                           max(x, min(c // 2, x + c - mask.bit_count())))
        assert oracle(starts, arcs, clamped)(sample) & sample == basis & sample
        tighter = sum(abs(c - h) for c, h in zip(clamped, half) if c is not None)
        assert miss <= 2 * tighter <= 2 * charge
    assert errors == [2 * e for e in sample_errors]
    return full + 1


def main():
    rng = Random(73301)
    count = 0
    for _ in range(500):
        m = rng.randint(1, 6)
        starts = [rng.randint(1, m) for _ in range(rng.randint(1, 8))]
        arcs = [(u, v) for u in range(1, m + 1) for v in range(m + 1)
                if u != v and rng.random() < (0.65 if v == 0 else 0.35)]
        caps = [rng.choice([0, 1, 1, 2, 3, 4, 5, None]) for _ in arcs]
        count += check(starts, arcs, caps)
    print(f"500 networks, {count} half-samples passed")


if __name__ == "__main__":
    main()
