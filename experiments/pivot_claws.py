"""Binary oracle checks for PIVOT_CLAWS. No comparison claim for this script."""
from collections import defaultdict, Counter
from itertools import combinations
from random import Random
from pivot_screen import greedy, transpose, optimum, update


def solve(rows, cols, w, frozen, pairs=None):
    adj = transpose(rows, cols)
    target = {x: min(s | {x}, key=w) for x, s in rows.items()}
    maxima = {max(s | {y}, key=w) for y, s in adj.items()}
    batch = {target[x]: x for x in rows if x in maxima}
    if len(batch) <= 2 * len(frozen):
        return None
    batch = {y: x for y, x in batch.items() if y not in frozen}
    known = (set(target.values()) & cols) | frozen
    fixed = {x for x in rows if x == target[x]}
    if pairs is None:
        pairs = []
        for y in sorted(known):
            group = [x for x in rows if target[x] == y]
            pairs.extend(zip(group[::2], group[1::2]))
    witnesses = set()
    for a, b in pairs:
        assert target[a] == target[b]
        v = min((rows[a] ^ rows[b]) | {a, b}, key=w)
        if v in rows:
            fixed.add(v)
        else:
            known.add(v)
            witnesses.add(a if v in rows[a] else b)

    key, blocked = {}, defaultdict(list)
    for x in witnesses:
        contacts = {y for y in rows[x] & known if w(y) < w(x)}
        assert len(contacts) >= 2
        if len(contacts) > 2:
            fixed.add(x)
        elif contacts & frozen:
            blocked[tuple(sorted(contacts))].append(x)
        else:
            key[x] = contacts

    for uv, group in blocked.items():
        for i in range(0, len(group)-2, 3):
            # Find a binary cocircuit avoiding both key columns.
            triple = group[i:i+3]
            S = next(set(t) for size in (1, 2, 3) for t in combinations(triple, size)
                     if all(len(set(t) & adj[y]) % 2 == 0 for y in uv))
            D = S | {y for y in cols if len(S & adj[y]) % 2}
            z = min(D, key=w)
            fixed.add(z if z in S else min(adj[z] & S))

    unit = {y: 1 << i for i, y in enumerate(cols)}
    vec = unit | {x: sum(unit[y] for y in rows[x]) for x in key}
    mask = sum(unit[y] for y in known)
    A = greedy({x: vec[x] & mask for x in known | key.keys()}, w, reverse=True)
    lifted = A | (cols - known)
    assert len(greedy({i: vec[i] for i in lifted}, w)) == len(cols)
    for x in key.keys() - A:
        D = {x}
        for y in lifted:
            S = (lifted - {y}) | {x}
            if len(greedy({i: vec[i] for i in S}, w)) == len(cols):
                D.add(y)
        z = min(D, key=w)
        if z != x:
            assert z in cols - known
            a = min(D & adj[z])
            triple = key[a] | {z}
            assert len(triple) == 3 and not triple & frozen
            return a, triple
        fixed.add(x)
    return batch, fixed


def check(rows, cols, w):
    G = optimum(rows, cols, w)
    X, Y = rows.keys() - G, cols & G
    dual = transpose(rows, cols)
    if any(len(rows[x] & Y) > 2 for x in X) or any(len(dual[y] & X) > 2 for y in Y):
        return None
    copies = [(rows, cols, w, X, Y), (dual, set(rows), lambda i: -w(i), Y, X)]
    frozen = [set(), set()]
    origins = [{y: {y} for y in Y}, {x: {x} for x in X}]
    used = [set(), set()]
    rounds = 0
    while True:
        plans = []
        for i, (r, c, price, lost, gained) in enumerate(copies):
            assert optimum(r, c, price) == (r.keys() - lost) | gained
            assert frozen[i] <= gained
            out = solve(r, c, price, frozen[i])
            if out is None:
                assert len(gained) <= 8 * len(frozen[i])
                return rounds, sum(map(len, frozen)) // 3
            batch, fixed = out
            if not isinstance(batch, dict):
                a, triple = out
                assert a not in lost and triple <= gained
                initial = (rows, dual)[i]
                for y in triple:
                    src = origins[i][y] & initial[a]
                    assert src and not src & used[i]
                    assert any(price(t) < price(a) for t in src)
                    used[i].update(src)
                frozen[i].update(triple)
                copies[i] = ({x: r[x] for x in r if x != a}, c, price, lost, gained)
                j = 1-i
                rr, cc, pp, ll, gg = copies[j]
                copies[j] = ({x: rr[x] - {a} for x in rr}, cc - {a}, pp, ll, gg)
                break
            assert set(batch) <= gained and set(batch.values()) <= lost
            assert not fixed & lost and not frozen[i] & batch.keys()
            k, a = len(lost), len(r)-len(lost)
            assert 8*len(batch) >= k
            assert 6*(a-len(fixed)) <= 5*a + 12*k + 4*len(frozen[i])*k
            plans.append(out)
        if len(plans) != 2:
            continue
        for i, (r, c, price, lost, gained) in enumerate(copies):
            batch, fixed = plans[i]
            r, c = update(r, c, price, {}, fixed, plans[1-i][1])
            for y in sorted(batch, key=price):
                x = batch[y]
                other = r[x] & gained - {y}
                assert len(other) <= 1
                for v in other:
                    origins[i][v].update(origins[i][y])
                del origins[i][y]
                r, c = update(r, c, price, {y:x}, set(), set())
                gained, lost = gained - {y}, lost - {x}
            copies[i] = r, c, price, lost, gained
        rounds += 1


if __name__ == '__main__':
    # Force the previous screen's bad pairing.
    R = {8:{0,2}, 7:{1}, 5:{0,1}, 6:{0,1,2}, 3:{0}, 4:{0}}
    assert solve(R, set(range(3)), int, set(), [(5,3),(6,4)]) == (6, {0,1,2})
    rng = Random(820)
    stats = Counter()
    for _ in range(4000):
        k = rng.randrange(3, 22)
        n = rng.randrange(k+2, 3*k+10)
        C = set(range(k))
        R = {k+i: {i,(i+1)%k} if i+1 < k else {i} for i in C}
        R.update({x:set(rng.sample(range(k), rng.randint(1, min(k, 6))))
                  for x in range(2*k, 2*k+n)})
        order = rng.sample(range(k), k) + rng.sample(list(range(2*k, 2*k+n)), n)
        order += rng.sample(list(range(k,2*k)), k)
        if rng.random() < .25:
            rng.shuffle(order)
        stats[check(R, C, order.index)] += 1
    print('Counts by (successful rounds, claws), None outside promise:', stats)
