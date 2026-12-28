"""Offline recursive simulation. Stand in for batched set maxima by Python max."""
from itertools import permutations, product
from random import Random


def scan(n, rank, key, depth):
    costs = []

    def circuit(B, x):
        if rank(B | {x}) > len(B):
            return None
        return {x} | {b for b in B if rank((B - {b}) | {x}) == len(B)}

    def batch(log, floor):
        keys = {b for _, c, _ in log if c for b in c if b >= floor}
        costs.append(len(keys) + len(log))
        return [None if c is None else max((b for b in c if b >= floor), key=key)
                for _, c, _ in log]

    def run(B, lo, end, floor, k):
        # Return through and including the first overflow in this call.
        if not k:
            trial = B.copy()
            log = []
            for x in range(lo, end):
                c = circuit(trial, x)
                if c is None:
                    trial.add(x)
                log.append((x, c, None))
            for j, b in enumerate(batch(log, floor)):
                x, c, _ = log[j]
                log[j] = (x, c, b)
                if b is not None and b != x:
                    return log[:j+1], True
            return log, False

        B = B.copy()
        loads = [0] * (end + 1)
        log = []
        s, i = floor, lo
        child_size = 0
        while i < end:
            old = i - s
            w = 1 + old
            while True:
                child_size += min(end - i, w) + old
                part, overflow = run(B, i, min(end, i+w), s, k-1)
                if overflow or i + w >= end:
                    break
                w *= 2
            previous = s
            for x, c, b in part:
                log.append((x, c, b))
                if b is None:
                    B.add(x)
                elif b != x:
                    B.remove(b)
                    B.add(x)
                    for gap in range(b+1, x+1):
                        loads[gap] += 1
                        if loads[gap] >= k:
                            s = max(s, gap)
                        if loads[gap] > k:
                            break
                    if loads[gap] > k:
                        break
            if max(loads) > k:
                break
            if overflow:
                assert s >= i
            i = x+1
            assert s >= previous
        assert child_size <= 12 * (end-floor)
        for j, b in enumerate(batch(log, floor)):
            x, c, guess = log[j]
            if b != guess:
                log[j] = (x, c, b)
                return log[:j+1], True
        return log, max(loads) > k

    log, overflow = run(set(), 0, n, 0, depth)
    return [b for _, _, b in log], overflow


def check(cols, weights):
    def rank(s):
        pivots = {}
        for j in s:
            v = cols[j]
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                pivots[v.bit_length()] = v
        return len(pivots)
    n = len(cols)
    key = weights.__getitem__
    old, history, depths = set(), [], []
    for x in range(n):
        new = set()
        for y in sorted(range(x+1), key=key):
            if rank(new | {y}) > len(new):
                new.add(y)
        history.append(next(iter(old-new), None if x in new else x))
        depths.append(max(rank(range(i)) - len(new.intersection(range(i)))
                          for i in range(x+2)))
        old = new
    for k in range(depths[-1]+2):
        stop = next((i+1 for i, d in enumerate(depths) if d > k), n)
        assert scan(n, rank, key, k) == (history[:stop], depths[-1] > k)
    return depths[-1]


if __name__ == '__main__':
    rng = Random(1098)
    d = [check(c, w) for c in product(range(4), repeat=4) for w in permutations(range(4))]
    for _ in range(1000):
        n = rng.randrange(5, 21)
        d.append(check([rng.randrange(128) for _ in range(n)], rng.sample(range(n), n)))
    for k in range(1, 6):
        cols = [1 << i for i in range(k)] + [1 << (k+i//2) for i in range(32)]
        cols += cols[:k][::-1]
        d.append(check(cols, list(reversed(range(len(cols))))))
    print(len(d), 'cases, depth histogram', {i:d.count(i) for i in sorted(set(d))})
