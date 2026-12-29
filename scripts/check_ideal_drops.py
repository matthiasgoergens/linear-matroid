"""Exercise legal slack projection and trigger-gap replacement on ideal tables."""
from collections import Counter
from random import Random

from check_drop_merge import bits, greedy, subsets

rng = Random(20261229)
stats = Counter()


def sample_order(keys, req, priority):
    seen = 0
    out = []
    while len(out) < len(keys):
        x = min((x for x in keys if not x & seen and not req[x] & ~seen),
                key=priority)
        out.append(x)
        seen |= x
    return out


def slack_graph(f, order):
    v = greedy(f, order)
    slack = {s: a - sum(v[x] for x in bits(s)) for s, a in f.items()}
    assert min(slack.values()) == 0
    arcs = {(x, y) for x in order for y in order if x != y and
            all(c or not s & y or s & x for s, c in slack.items())}
    return slack, arcs


def projection(f, keys, arcs, slack, pi, part):
    # Start from random K, then cover all backward crossings.
    k = sum(x for x in keys if rng.randrange(8) == 0)
    for x, y in sorted(arcs):
        if part[x] < part[y] and pi.index(x) > pi.index(y) and not (x | y) & k:
            k |= rng.choice([x, y])
    tau = sorted(pi, key=part.get)
    h = {}
    for s, c in slack.items():
        t = s & ~k
        h[t] = min(c, h.get(t, c))
    lifts = {t: 0 for t in h}
    for s, c in slack.items():
        if c == h[s & ~k]:
            lifts[s & ~k] |= s
    for t, a in lifts.items():
        assert slack[a] == h[t]
        for x in bits(t):
            if t ^ x in h:
                assert not lifts[t ^ x] & ~a
    a, b = ([x for x in order if not x & k] for order in (pi, tau))
    assert greedy(h, a) == greedy(h, b)
    v = greedy(h, a)
    for order in (pi, tau):
        w = greedy(slack, order)
        stats['changed increments'] += sum(v[x] != w[x] for x in v)
    stats['projections'] += 1
    stats['multiple removals'] += k.bit_count() > 1
    stats['different W orders'] += a != b


def run(n):
    full = (1 << n) - 1
    keys = list(bits(full))
    rng.shuffle(keys)
    req = {}
    for x in keys:
        req[x] = 0
        for y in req:
            if y != x and rng.randrange(6) == 0:
                req[x] |= y | req[y]
    rows = [({x: rng.randrange(4) for x in keys if rng.randrange(2)}, rng.randrange(1, 9))
            for _ in range(4)]
    f = {s: sum(min(c, sum(w.get(x, 0) for x in bits(s))) for w, c in rows)
         for s in subsets(full) if all(not req[x] & ~s for x in bits(s))}
    slack, arcs = slack_graph(f, keys)
    tr = [x for x in keys if rng.randrange(4) == 0]
    part = {x: sum(keys.index(t) < keys.index(x) for t in tr) for x in keys}
    pi = sample_order(keys, req, lambda _: rng.random())
    projection(f, keys, arcs, slack, pi, part)

    # Consecutive true blocks are enough to test the replacement invariant.
    anchors = {x for x in keys if rng.randrange(3) == 0}
    slot = {x: 2 * len(anchors.intersection(keys[:i])) + int(x in anchors)
            for i, x in enumerate(keys)}
    dates = [slot[t] + int(t in anchors) for t in tr]
    permanent = set(tr) | {x for x in keys if x not in anchors and any(
        slot[x] == slot[t] and keys.index(x) < keys.index(t) for t in tr)}
    good = set()
    lo = {x: slot[x] if x in anchors else 0 for x in keys}
    for _ in range(3):
        for x in keys:
            if x not in permanent and rng.randrange(2):
                good.add(x)
                lo[x] = max([lo[x]] + [dates[part[y]] for y, z in arcs
                                      if z == x and part[y] < part[x]])
            lo[x] = max([lo[x]] + [lo[y] for y in bits(req[x])])
            assert lo[x] <= slot[x]
        chain = sorted(good, key=lambda x: (lo[x], keys.index(x)))
        provisional = {x: sum(d <= lo[x] for d in dates) if x in good else part[x]
                       for x in keys if x not in tr}
        gap = {x: min(v for y, v in provisional.items() if y == x or req[y] & x)
               for x in provisional}
        stats['bad moves'] += sum(gap[x] < part[x] for x in gap if x not in good)
        new = []
        for i in range(len(tr)+1):
            group = [x for x in keys if gap.get(x) == i]
            extra = {x: (req[x] & sum(group)) |
                     (sum(y for y in chain[:chain.index(x)] if y in group)
                      if x in good else 0) for x in group}
            new.extend(sample_order(group, extra, lambda _: rng.random()))
            if i < len(tr):
                new.append(tr[i])
        assert [x for x in new if x in good] == chain
        _, updated = slack_graph(f, new)
        stats['graph changes'] += updated != arcs
        arcs = updated
        for x, y in arcs:
            assert part[x] <= part[y]
            if part[x] < part[y]:
                assert new.index(y) > new.index(tr[part[x]])
                if y in good:
                    assert lo[y] >= dates[part[x]]
        stats['replacements'] += 1


if __name__ == '__main__':
    for _ in range(2000):
        run(8)
    print(dict(stats))
