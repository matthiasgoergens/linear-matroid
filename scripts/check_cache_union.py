"""Check both solves for every restriction of randomly blocked binary rows."""
from random import Random

from check_double_sample import E, KEYS, ROWS, binary, greedy


def check(rng):
    rows = [binary(rng) for _ in ROWS]
    blocks = []
    for row in rows:
        parts = [0]*rng.randrange(1, 5)
        for x in KEYS:
            if x in row:
                parts[rng.randrange(len(parts))] |= x
        blocks.append(parts)
    unions = [{0}]
    for row in rows:
        unions += [{a | b for a in u for b in row} for u in unions]
    opened = 0
    for live in range(E+1):
        cache = [[(g & live, greedy(row, g & live)) for g in parts]
                 for row, parts in zip(rows, blocks)]
        for a, union in enumerate(unions):
            selected = [pair for i, bit in enumerate(ROWS) if bit & a for pair in cache[i]]
            reps = 0
            for _, local in selected:
                reps |= local
            first = greedy(union, reps)
            kept = reps
            for g, local in selected:
                if first & local:
                    kept |= g
            exact = greedy(union, live)
            assert greedy(union, kept) == exact
            opened += bool(exact & ~reps)
            for row, parts in zip(rows, cache):
                updated = 0
                for g, local in parts:
                    updated |= greedy(row, g & ~exact) if local & exact else local
                assert greedy(row, updated) == greedy(row, live & ~exact)
    return opened


if __name__ == "__main__":
    rng = Random(171695)
    count = sum(check(rng) for _ in range(500))
    assert count > 0
    print("128000 pilot restrictions passed;", count, "needed expansion")
