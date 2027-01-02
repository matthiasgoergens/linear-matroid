"""Check the proof on binary matroids. Full orders here are a test oracle."""
from itertools import permutations, product
from random import Random


def greedy(cols, order, contracted=()):
    pivots, wins = {}, set()
    for i in [*contracted, *order]:
        x = cols[i]
        while x:
            b = x.bit_length()
            if b not in pivots:
                pivots[b] = x
                wins.add(i)
                break
            x ^= pivots[b]
    return wins.difference(contracted)


def best(group, wins):
    return min((set(group[:i]) for i in range(len(group)+1)),
               key=lambda p: len(p ^ wins))


def check(cols, groups, rng):
    # The index is the true price, including public tie breaks.
    n, g = len(cols), len(groups)
    w = (n+g-1)//g
    chunks = []
    for group in groups:
        for i in range(0, len(group), w):
            chunk = group[i:i+w]
            pad = w-len(chunk)
            chunk.extend(range(len(cols), len(cols)+pad))
            cols.extend([0]*pad)
            chunks.append(chunk)
    assert len(chunks) <= 2*g
    live = set(range(len(cols)))
    truth = greedy(cols, sorted(live))
    target = set.union(*(best(group, truth) for group in groups))
    d = len(target ^ truth)
    yes = set()
    bad = False
    while True:
        answer = greedy(cols, sorted(live), yes)
        if not bad:
            assert len(answer ^ (target & live)) <= d
            assert len((yes | answer) ^ truth) <= 2*d
        if w < 4:
            return d, len((yes | answer) ^ truth)
        a = w//4
        for chunk in chunks:
            middle = chunk[a:-a]
            probes = rng.choices(middle, k=3)
            vote = sum(x in answer for x in probes) >= 2
            if vote:
                piece = set(chunk[:a])
                yes.update(piece)
                del chunk[:a]
            else:
                piece = set(chunk[-a:])
                del chunk[-a:]
            if any((x in target) != vote for x in piece):
                assert sum((x in answer) != (x in target) for x in probes) >= 2
                bad = True
            live -= piece
        w -= a


def exhaustive():
    # For a fixed basis compare extension enumeration with acyclic matchings.
    for cols in product(range(4), repeat=4):
        groups = [[0, 1], [2, 3]]
        worst = {}
        for order in permutations(range(4)):
            b = frozenset(greedy(cols, order))
            d = sum(order.index(x) < order.index(y) and x not in b and y in b
                    for pair in groups for x, y in (pair, pair[::-1]))
            worst[b] = max(worst.get(b, 0), d)
        for b, d in worst.items():
            arcs = {(y, x) for y in b for x in set(range(4))-b
                    if len(greedy(cols, [*(b-{y}), x])) == len(b)}
            eligible = [(x, y) for pair in groups for x, y in (pair, pair[::-1])
                        if x not in b and y in b]

            def possible(edges):
                left = set(range(4))
                while left:
                    ready = left - {y for x, y in edges if x in left}
                    if not ready:
                        return False
                    left -= ready
                return True

            assert d == max(sum(bits) for bits in product(range(2), repeat=len(eligible))
                            if possible(arcs | {e for e, on in zip(eligible, bits) if on}))


if __name__ == '__main__':
    exhaustive()
    rng = Random(812)
    exact = 0
    for trial in range(3000):
        n = rng.randrange(1, 100)
        r = rng.randrange(1, n+1)
        cols = [rng.getrandbits(r) if trial % 2 else rng.choice([0, 1 << rng.randrange(r)])
                for _ in range(n)]
        groups = [[] for _ in range(rng.randrange(1, min(9, n)+1))]
        for x in range(n):
            rng.choice(groups).append(x)
        d, error = check(cols, [a for a in groups if a], rng)
        if not d:
            assert not error
            exact += 1
    print(f'256 exhaustive instances, 3000 random trials ({exact} exact-prefix cases)')
