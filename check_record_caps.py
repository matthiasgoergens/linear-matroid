"""Public decoder and independent audit of the rejected offers."""
from collections import Counter
from random import Random


def encode(k):
    d = max(0, k.bit_length() - 1)
    return '1' * d + '0' + format(k, '0%db' % (d + 1))


def decode(word, menus):
    old = int(word[0])
    d = word.index('0', 1) - 1
    assert len(word) == 2 * d + 3
    return menus[old][int(word[2+d:], 2)]


def replay(offers, ranks, stream):
    # Each row is (neighbours with visible offers, lo, hi, witness).
    cap = offers.copy()
    origin = {}
    spent, previous, pairs, trips = set(), [], set(), set()
    total = Counter()
    for t, (neighbours, lo, hi, w) in enumerate(stream):
        assert w in neighbours and lo <= ranks[w] <= offers[w] <= hi
        assert all(ranks[s] <= min(cap[s], hi) for s in neighbours)
        menus = [sorted({cap[s] for s in neighbours
                         if (cap[s] < offers[s]) == b}, reverse=True)
                 for b in (False, True)]
        b = int(cap[w] < offers[w])
        menu = menus[b]
        k = next(i for i, v in enumerate(menu) if v <= hi)
        word = str(b) + encode(k)
        assert lo <= decode(word, menus) <= hi
        total['bits'] += len(word)
        total['requests'] += 1
        total['old' if b else 'fresh'] += k
        rows = []
        for v in menu[:k]:
            s = next(s for s in neighbours if cap[s] == v and (cap[s] < offers[s]) == b)
            if not b:
                assert s not in spent
                spent.add(s)
                continue
            i = origin[s]
            assert s in previous[i] and all(r not in previous[i] for r in rows)
            assert (i, t) not in pairs and (s, i) not in trips
            pairs.add((i, t))
            trips.add((s, i))
            rows.append(s)
        previous.append(neighbours)
        for s in neighbours:
            if hi < cap[s]:
                cap[s], origin[s] = hi, t
    return total


def plane_stream(q):
    # q prime. Preload each point and each line's private source.
    n = q*q
    offers = [5*n]*(n) + [3*n-i for i in range(n)]
    rows = [({s, 3*n+s}, 1, 4*n+s, 3*n+s) for s in range(n)]
    for i in range(n):
        # A separate helper witnesses this preparatory request.
        offers.append(2*n-i)
        rows.append(({n+i, 2*n+i}, 1, 2*n-i, 2*n+i))
    for i in range(n):
        offers.append(4*n+i)
        a, b = divmod(i, q)
        line = {x*q+(a*x+b) % q for x in range(q)}
        rows.append((line | {n+i}, 1, 3*n-i, n+i))
    return offers, rows


def plane(q):
    offers, rows = plane_stream(q)
    result = replay(offers, [1]*len(offers), rows)
    assert result['old'] == q**3
    return result


if __name__ == '__main__':
    rng, sums = Random(919), Counter()
    for _ in range(2000):
        n = rng.randrange(3, 46)
        ranks = [rng.randint(1, 40) for _ in range(n)]
        offers = [rng.randint(x, 120) for x in ranks]
        rows = []
        for t in range(n):
            w = rng.randrange(n)
            hi = rng.randint(offers[w], 120)
            neighbours = {w} | {s for s in range(n) if ranks[s] <= hi and rng.randrange(3)}
            rows.append((neighbours, rng.randint(1, ranks[w]), hi, w))
        sums.update(replay(offers, ranks, rows))
    print('random', sums)
    for q in (2, 3, 5, 7, 11, 17, 31):
        print(q, plane(q))
