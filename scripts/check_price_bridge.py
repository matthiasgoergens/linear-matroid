"""Check first-crossing bridges for nondecreasing hidden rank gaps.

Positions are zero based, ranks are 1..n, and gap j follows rank j.
The checker knows the prices. Packing itself uses only child comparisons.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from random import Random


def build(w, caps):
    """Each pack lists its representative last. Record all child lists."""
    nodes = [[(i,)] for i in range(len(w))]
    layers = []
    assert len(caps) == (len(w)-1).bit_length()
    for h, cap in enumerate(caps, 1):
        assert 1 <= cap and (h == 1 or caps[h-2] <= cap)
        parents, layer = [], []
        for i in range(0, len(nodes), 2):
            children = sorted((p for node in nodes[i:i+2] for p in node),
                              key=lambda p: w[p[-1]])
            out, batches = [], []
            for p in children:
                if not out or len(out[-1]) + len(p) > cap:
                    out.append(())
                    batches.append([])
                out[-1] += p
                batches[-1].append(p)
            for group in out:
                assert len(group) <= cap
                # Every child maximum is certified by induction and the
                # sorted child list certifies the output representative.
                assert max(group, key=w.__getitem__) == group[-1]
            parents.append(out)
            layer.append(batches)
        nodes = parents
        layers.append((cap, layer))
    return layers


def check(w, layers, price, stats):
    live = {i for i, v in enumerate(w) if v <= price[i]}
    for h, (cap, layer) in enumerate(layers, 1):
        boundary = 0
        last = last_uncut = 0
        for j, batches in enumerate(layer):
            kept, raw = set(), set()
            straddlers = lost = 0
            clients = Counter()
            for group in batches:
                lo = w[group[0][-1]]
                hi = w[group[-1][-1]]
                discard = lo <= boundary < hi
                straddlers += discard
                for child in group:
                    c = child[-1]
                    for x in child:
                        if x not in live:
                            continue
                        assert w[x] <= w[c] <= price[x]
                        if hi <= price[x]:
                            continue
                        live.remove(x)
                        raw.add(c)
                        stats['first crossings'] += 1
                        if discard:
                            lost += 1
                        else:
                            assert boundary < w[c]
                            kept.add(c)
                            clients[c] += 1
            assert straddlers <= 1 and lost <= cap
            stats['discarded clients'] += lost
            # Read each surviving representative once, in the original
            # sorted child list, without sorting the retained set afresh.
            for group in batches:
                for child in group:
                    c = child[-1]
                    if c in raw:
                        stats['uncut descents'] += last_uncut > w[c]
                        last_uncut = w[c]
                    if c in kept:
                        assert last < w[c]
                        assert 1 <= clients[c] <= len(child)
                        stats['shared bridges'] += clients[c] > 1
                        stats['cross-node comparisons'] += bool(last and last <= boundary)
                        last = w[c]
            boundary = price[min(len(w), (j+1) << h)-1]
            assert last <= boundary
    # No first crossing means the top pack still provides an upper bound.
    if layers:
        for group in layers[-1][1][0]:
            for child in group:
                for x in child:
                    assert (x in live) == (w[group[-1][-1]] <= price[x])
    stats['assignments'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n in range(1, 6):
        for w in permutations(range(1, n+1)):
            for caps in combinations_with_replacement(range(1, n+1), (n-1).bit_length()):
                if any(q > 2**h for h, q in enumerate(caps, 1)):
                    continue
                layers = build(w, caps)
                for p in combinations_with_replacement(range(n+1), n):
                    check(w, layers, p, stats)
    print('Exhaustive through five labels:', dict(stats))
    rng = Random(409)
    for _ in range(1500):
        n = rng.randint(6, 250)
        w = rng.sample(range(1, n+1), n)
        caps = [1]
        for h in range(1, (n-1).bit_length()+1):
            caps.append(rng.randint(caps[-1], 2**h))
        p = sorted(rng.choices(range(n+1), k=n))
        check(w, build(w, caps[1:]), p, stats)
        # Reversing both axes implements the lower bridges for the other side.
        u = [n+1-x for x in reversed(w)]
        check(u, build(u, caps[1:]), [n-x for x in reversed(p)], stats)
    assert all(stats[k] for k in ('discarded clients', 'cross-node comparisons',
                                  'shared bridges', 'uncut descents'))
    print('Including seeded trials:', dict(stats))
