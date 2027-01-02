"""Binary differential tests for ACTIVE_PIVOTS. Uses sorting and full graph
reconstruction as oracles. Measures live volume, not comparison count."""
from itertools import permutations
from random import Random
from collections import Counter
from pivot_screen import greedy, transpose, optimum, update


def check(R, C, w):
    G = optimum(R, C, w)
    changed = set(R) ^ G
    known = set()
    sleeping = set()
    cache = {}
    total = rounds = 0
    n = len(R)+len(C)
    while True:
        assert optimum(R, C, w) == (R.keys() ^ changed)
        T = transpose(R, C)
        live = (R.keys() | C) - sleeping
        total += len(live)
        reverse = lambda x: -w(x)
        nbr = {x:{y for y in s if key(y) < key(x)}
               for side,key in [(R,w),(T,reverse)] for x,s in side.items()}
        if any(len(s & changed) > 2 for s in nbr.values()):
            assert rounds == 0
            return None
        for x in sleeping:
            assert nbr[x] == cache[x] and len(nbr[x]) == 2 and nbr[x] <= known
        nominee = {}
        for side, key in [(R,w), (T,reverse)]:
            for x in side:
                fresh = {y for y in nbr[x] if x in live and y in live}
                old = {y for y in nbr[x] if x in sleeping or y in sleeping}
                for y in old:
                    assert (x in sleeping and y in cache[x]) or (y in sleeping and x in cache[y])
                assert fresh | old == nbr[x]
                nominee[x] = min(fresh | old | {x}, key=key)
        batch = {y:x for x,y in nominee.items() if x in R and x != y and nominee[y] == x}
        r = len(batch)
        if not r:
            assert not changed and total <= 14*n
            return rounds, total
        old_volume = len(live)
        fixed = {x for x,y in nominee.items() if x == y}
        known |= set(nominee.values()) - fixed
        assert known <= changed and len(changed-known) <= 2*r
        open_set = {x for x in known if len(nbr[x] & known) < 2}
        assert len(open_set) <= 2*r
        fixed |= {x for x in live-known if nbr[x] & (known-open_set)}
        groups = {}
        for x in live-known-fixed:
            groups.setdefault(nominee[x], []).append(x)
        for side, key in [(R,w),(T,reverse)]:
            W = set()
            for y, group in groups.items():
                if group[0] not in side:
                    continue
                for a,b in zip(group[::2],group[1::2]):
                    v = min((side[a] ^ side[b]) | {a,b}, key=key)
                    if v in side:
                        fixed.add(v)
                    else:
                        assert v in live
                        known.add(v)
                        W.add(a if v in side[a] else b)
            coords = {y for z in W for y in nbr[z] & known}
            assert len(coords) <= 2*r + len(changed - set(nominee.values()))
            assert coords <= live and coords <= changed
            unit = {y:1 << i for i,y in enumerate(coords)}
            vec = {x:sum(unit[y] for y in side[x] & coords) for x in W}
            fixed |= W - greedy(unit | vec, key, reverse=True)
        assert known <= changed and not fixed & changed
        saturated = {x for x in known if len(nbr[x] & known) == 2}
        fixed |= {x for x in live-known if nbr[x] & saturated}
        assert not fixed & changed
        targets = set(batch) | set(batch.values())
        sleeping = {x for x in saturated-targets if not nbr[x] & targets}
        cache = {x:nbr[x] & known for x in sleeping}
        R, C = update(R, C, w, batch, set(R) & fixed, C & fixed)
        known -= targets
        changed -= targets
        assert 2*len((R.keys() | C) - sleeping) <= old_volume + 24*r
        rounds += 1


if __name__ == '__main__':
    stats = Counter()
    def test(R, C, w):
        out = check(R, C, w)
        stats[out and out[0]] += 1

    for mask in range(64):
        R = {i:{3+j for j in range(2) if mask >> (2*i+j) & 1} for i in range(3)}
        for order in permutations(range(5)):
            test(R, {3,4}, order.__getitem__)
    rng = Random(137)
    for _ in range(5000):
        n = rng.randrange(6, 30)
        rank = rng.randrange(1, n)
        C = set(range(rank, n))
        density = rng.choice([0.08, 0.2, 0.6])
        R = {i:{j for j in C if rng.random() < density} for i in range(rank)}
        test(R, C, rng.sample(range(n), n).__getitem__)
    print('Round counts, None outside promise:', stats)
    # Two paths with every dormant edge from first rows to later columns.
    for k in [4,16,64,128]:
        R = {2*k+i:{i,i-1} - {-1} | set(range(k,2*k)) for i in range(k)}
        R.update({3*k+i:{k+i,k+i-1} - {k-1} for i in range(k)})
        order = list(range(k)) + list(reversed(range(2*k,3*k)))
        order += list(range(k,2*k)) + list(reversed(range(3*k,4*k)))
        prices = {x:i for i,x in enumerate(order)}
        rounds,total = check(R, set(range(2*k)), prices.__getitem__)
        assert rounds == k
        print('Size, rounds, live volume:', 4*k, rounds, total)
