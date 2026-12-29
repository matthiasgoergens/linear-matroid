"""Exhaust arrival orders on small binary matroids. See SWING_INSERT.md."""
from itertools import permutations
from random import Random
from math import factorial
from functools import lru_cache
from fractions import Fraction


def check(columns, edges):
    # Label order is the true order. Derive rules independently by enumerating
    # compatible orders and recording counterexamples to each implication.
    n = len(columns)
    labels = range(n)
    full = (1 << n) - 1
    members = [[x for x in labels if t >> x & 1] for t in range(full+1)]
    span = [{0}]
    for c in columns:
        span += [u | {v ^ c for v in u} for u in span]
    rank = [len(u).bit_length()-1 for u in span]

    def greedy(order, base=0):
        ans = 0
        for x in order:
            if rank[base | 1 << x] > rank[base]:
                ans |= 1 << x
            base |= 1 << x
        return ans

    optimum = greedy(labels)
    first = [[True]*n for _ in members]
    last = [[True]*n for _ in members]
    for order in permutations(labels):
        if any(order.index(a) > order.index(b) for a, b in edges):
            continue
        win = greedy(order)
        u = 0
        for x in order:
            for t in range(1, full+1):
                if not t >> x & 1:
                    continue
                if win >> x & 1:
                    if not t & ~(u | 1 << x):
                        last[t][x] = False
                elif not t & u:
                    first[t][x] = False
            u |= 1 << x

    rules = [[] for _ in labels]
    s = 1
    for t, xs in enumerate(members):
        if not any(first[t][x] or last[t][x] for x in xs):
            s = max(s, len(xs))
        for x in xs:
            if first[t][x] or last[t][x]:
                rules[x].append(t)

    # Enumerate orders on each support, allowing a last arrival only
    # when no rule on the prefix names it. Compute sigma separately.
    sigma = [0] * len(members)
    for v, xs in enumerate(members):
        if not xs:
            continue
        if not any(first[v][x] or last[v][x] for x in xs):
            sigma[v] = len(xs)
        else:
            sigma[v] = max(sigma[v ^ (1 << x)] for x in xs)
        valid = 0
        for order in permutations(xs):
            prefix = 0
            for x in order:
                prefix |= 1 << x
                if any(not t & ~prefix for t in rules[x]):
                    break
            else:
                valid += 1
        assert valid <= sigma[v]**len(xs)

    proof = {}
    table = {}
    costs = {}
    far = 0
    for v, xs in enumerate(members):
        mass = 0
        for x in xs:
            a = v ^ (1 << x)
            anchors = members[a]
            active = [t for t in rules[x] if not t & ~v]
            d = min((xs.index(members[t][-1])-xs.index(members[t][0])+1
                     for t in active), default=len(xs))
            score = (d.bit_length()-1)//2
            mass += 2**score
            lo = max((min(members[t ^ (1 << x)], default=n)
                      for t in active if first[t][x]), default=-1)
            hi = min((max(members[t ^ (1 << x)], default=-1)
                      for t in active if last[t][x]), default=n)
            decision = 1 if x < lo else 0 if x > hi else None
            if decision is None:
                p = xs.index(x)
                fingers = [0, len(anchors)] + [anchors.index(y)+1
                                               for y in (lo, hi) if y in anchors]
                f = min(abs(p-i) for i in fingers)
                assert f <= d
                c = costs[a, x] = f.bit_length()
                # A far arrival cannot be named using earlier anchors
                # in any true interval of length at most 2**k.
                k = 1
                while k < c:
                    far += 1
                    assert all(members[t][-1]-members[t][0]+1 > 2**k
                               for t in active)
                    k *= 2
                # Exhaust the capped random radius law. Test endpoints
                # using only comparisons between x and actual anchors.
                cap = n.bit_length()
                for price in (1, 3):
                    survival = Fraction(1)
                    admitted = Fraction(0)
                    for k in range(cap+1):
                        r = 2**k - 1
                        def inside(i):
                            lo, hi = max(0, i-r), min(len(anchors), i+r)
                            return ((lo == 0 or anchors[lo-1] < x) and
                                    (hi == len(anchors) or x < anchors[hi]))
                        success = any(inside(i) for i in fingers)
                        assert success == (c <= k)
                        probability = survival if k == cap else survival/(price+k+1)
                        if success:
                            admitted += probability
                        survival -= probability
                    assert admitted*c == (1-admitted)*price
            else:
                assert decision == (optimum >> x & 1)
                proof[a,x] = (x,lo) if decision else (hi,x)
            table[a, x] = decision, score
        assert mass <= 5*s*len(xs)

    # Determine initial possible exchanges independently by adjacent swaps.
    legal = {pi:greedy(pi) for pi in permutations(labels)
             if all(pi.index(x) < pi.index(y) for x,y in edges)}

    def swaps(worlds):
        return {tuple(sorted(pi[i:i+2])) for pi in worlds for i in range(n-1)
                if (q := pi[:i]+pi[i:i+2][::-1]+pi[i+2:]) in worlds
                and legal[pi] != legal[q]}

    possible = swaps(legal)
    penalties = [sum(x not in v and y not in v for x,y in possible) for v in members]

    @lru_cache(None)
    def race(pilot, omitted):
        # Keep pair tests, the sorted chain and membership witnesses.
        # Failed range comparisons need not be kept.
        selected = pilot
        tested = set()
        cost = [0]*n
        visits = [0]*n
        for x in members[omitted]:
            v = pilot | (1 << x)
            span = min((members[t][-1]-members[t][0]+1
                        for t in rules[x] if not t & ~v), default=n)
            cost[x] = span.bit_length()
        while True:
            edge = next(((a,b) for a,b in sorted(possible)
                         if (a,b) not in tested and omitted >> a & 1 and omitted >> b & 1),None)
            if not edge:
                break
            tested.add(edge)
            for x in edge:
                visits[x] += 1
                decision, _ = table[selected,x]
                if decision is not None:
                    assert decision == optimum >> x & 1
                elif costs[selected,x] <= visits[x]:
                    selected |= 1 << x
                else:
                    assert visits[x] < cost[x]
                    continue
                omitted ^= 1 << x
        assert all(len(tested) <= p+sum(1+cost[x] for x in v)
                   for p,v in zip(penalties,members))
        fixed = full ^ (selected | omitted)
        tests = [proof[selected,x] for x in members[fixed]] + list(tested)
        worlds = {pi for pi in legal
                  if all(a < 0 or b >= n or pi.index(a)<pi.index(b) for a,b in tests) and
                  [x for x in pi if selected >> x & 1] == members[selected]}
        residual = swaps(worlds)
        assert all(sum(x in e for e in residual) <= 1 for x in labels)
        # The fixed bits were certified again on the grown chain.
        assert all(legal[pi] == optimum for pi in worlds
                   if all(pi.index(x)<pi.index(y) for x,y in residual))
        return len(tested)

    def gaps(a, todo):
        z = [[] for _ in range(len(members[a])+1)]
        for x in members[todo]:
            if table[a, x][0] is None:
                z[sum(y < x for y in members[a])].append(x)
        return z

    # Use a small crowding threshold to exercise the potential drop.
    B = 1
    moment = central = 0
    for arrival in permutations(labels):
        a = win = score = 0
        todo = full
        for x in arrival:
            old = gaps(a, todo)
            todo ^= 1 << x
            decision, g = table[a, x]
            drop = 0
            if decision is None:
                group = next(t for t in old if x in t)
                if len(group) >= 4*B and x in group[B:-B]:
                    drop = B
                    central += 1
                a |= 1 << x
                score += g
            elif decision:
                win |= 1 << x
            new = gaps(a, todo)
            assert sum(max(0, len(t)-B) for t in new)+drop <= sum(
                max(0, len(t)-B) for t in old)
        assert win | greedy(members[a], win) == optimum
        moment += 2**score
    assert moment <= factorial(n)*(10*s)**n

    @lru_cache(None)
    def potential(a, todo):
        return sum(max(0, len(t)-B) for t in gaps(a, todo))

    @lru_cache(None)
    def explore(a, todo, win, omitted):
        # Reach every state of the budgeted variant. A positive score
        # makes both admission and omission possible at any finite price.
        if not todo:
            race(a, omitted)
            early = greedy(members[a], win)
            late = greedy(members[a], win | omitted)
            carry = early ^ late
            assert not late & ~early
            assert carry.bit_count() <= omitted.bit_count()
            fixed = win | late
            assert fixed | greedy(members[carry | omitted], fixed) == optimum
            return 1
        paths = 0
        for x in members[todo]:
            bit = 1 << x
            rest = todo ^ bit
            decision, _ = table[a, x]
            if decision is None:
                group = next(t for t in gaps(a, todo) if x in t)
                drop = B if len(group) >= 4*B and x in group[B:-B] else 0
                assert potential(a | bit, rest) + drop <= potential(a, todo)
                paths += explore(a | bit, rest, win, omitted)
                if costs[a, x]:
                    assert potential(a, rest) <= potential(a, todo)
                    paths += explore(a, rest, win, omitted | bit)
            else:
                paths += explore(a, rest, win | (bit if decision else 0), omitted)
        return paths

    return factorial(n), central, far, explore(0, full, 0, 0)


if __name__ == '__main__':
    rng = Random(20261228)
    total = drops = paths = bands = 0
    for n in range(4, 8):
        for density in (0, .15, .4):
            edges = [(a, b) for b in range(n) for a in range(b)
                     if rng.random() < density]
            count, hits, far, branches = check([rng.randrange(1, 16) for _ in range(n)], edges)
            total += count
            bands += far
            drops += hits
            paths += branches
    assert bands and drops and paths > total
    print(bands, "far arrival states checked")
    print(paths, 'budgeted arrival and admission paths checked')
    print(total, 'arrival orders checked,', drops, 'central splits')
