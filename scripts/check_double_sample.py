"""Enumerate both sampling coins on small families of arbitrary binary rows."""
from random import Random

N = 5
E = (1 << N) - 1
K = 3
KEYS = [1 << x for x in range(N)]
ROWS = [1 << i for i in range(K)]


def binary(rng):
    cols = [rng.randrange(8) for _ in KEYS]
    ok = set()
    for s in range(E+1):
        span = {0}
        for bit, x in zip(KEYS, cols):
            if bit & s:
                span |= {v ^ x for v in span}
        if len(span) == 1 << s.bit_count():
            ok.add(s)
    return ok


def greedy(ok, s, start=0):
    g = start
    for x in KEYS:
        if x & s and g | x in ok:
            g |= x
    return g ^ start


def check(rng):
    rows = [binary(rng) for _ in ROWS]
    unions = [{0}]
    for ok in rows:
        unions += [{a | b for a in u for b in ok} for u in unions]
    wins = [[greedy(u, s) for s in range(E+1)] for u in unions]
    hidden = rng.randrange(E+1)
    clean = [greedy(r, E ^ hidden) for r in rows]
    bad = [[0]*len(unions) for _ in range(E+1)]
    # Keys that can win after any deletions preserving the clean basis.
    possible = []
    for r, g in zip(rows, clean):
        envelope = sum(x for x in KEYS if x & greedy(r, g | x))
        for live in range(E+1):
            if not g & ~live:
                assert greedy(r, live) == greedy(r, live & envelope)
        possible.append(envelope)
    unstable = [[0]*len(unions) for _ in range(E+1)]
    spill = 0
    for a, u in enumerate(unions):
        lengths = [0]*K
        squares = [0]*K
        for s in range(E+1):
            f = wins[a][s]
            shared = sum(x for x in KEYS if x & wins[a][s | x])
            for i, bit in enumerate(ROWS):
                v = unions[a | bit]
                lights = sum(x for x in KEYS if x & wins[a | bit][s | x])
                assert shared & ~lights == 0
                extra = lights ^ shared
                lengths[i] += extra.bit_count()
                squares[i] += extra.bit_count()**2
                for x in KEYS:
                    if not x & shared:
                        assert (x & extra) == (x & greedy(v, (s | x) ^ f, f))
                unstable[s][a] += bool(possible[i] & ~lights)
                bad[s][a] += (clean[i] & ~lights).bit_count()
                if s == E and not clean[i] & f:
                    spill += greedy(rows[i], E ^ f) != clean[i]
        for i in range(K):
            d = greedy(rows[i], E).bit_count()
            assert lengths[i] <= (E+1)*2*d
            assert squares[i] <= (E+1)*(4*d*d+2*d)
    for s in range(E+1):
        assert sum(unstable[s]) <= 2*len(unions)*(hidden & s).bit_count()
        assert sum(bad[s]) <= 2*len(unions)*(hidden & s).bit_count()
    assert spill <= 2*len(unions)*hidden.bit_count()


if __name__ == "__main__":
    rng = Random(171695)
    for _ in range(500):
        check(rng)
    print("500 binary families, 128000 joint samples passed")
