"""Search and certificate checks for binary serial symmetric exchange.

Python 3.10+. Rows are binary strings. Command-line labels are one-based.
A state is the mask of the current first basis. Its complement is the second.
"""
import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def read_matrix(path):
    rows = path.read_text().splitlines()
    if not rows or any(len(s) != 2 * len(rows) or set(s) - set("01") for s in rows):
        raise ValueError("expected r binary rows of length 2r")
    return tuple(int("".join(col), 2) for col in zip(*rows))


def independent(cols, mask):
    pivots = {}
    for bit in bits(mask):
        x = cols[bit.bit_length() - 1]
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
        if not x:
            return False
    return True


def pair_oracle(cols):
    full = (1 << len(cols)) - 1

    @cache
    def legal(x):
        return (0 <= x <= full and x.bit_count() * 2 == len(cols)
                and independent(cols, x) and independent(cols, full ^ x))
    return legal


def solve(full, start, legal):
    if not legal(start):
        raise ValueError("input is not a pair of complementary bases")
    dead = set()

    def visit(x):
        if x == full ^ start:
            return [x]
        if x in dead:
            return None
        for a in bits(x & start):
            for b in bits(full & ~(x | start)):
                y = x ^ a ^ b
                if legal(y):
                    tail = visit(y)
                    if tail is not None:
                        return [x] + tail
        dead.add(x)
        return None

    path = visit(start)
    return {"path": path} if path else {"cut": sorted(dead)}


def verify(full, start, legal, cert):
    """Verify directly, with no search. For a cut, check every successor."""
    if not legal(start):
        return False
    target = full ^ start
    if set(cert) == {"path"}:
        path = cert["path"]
        if (len(path) != start.bit_count()+1 or path[0] != start
                or path[-1] != target or not all(map(legal, path))):
            return False
        return all((x ^ y).bit_count() == 2 and (y & start).bit_count()
                   == (x & start).bit_count()-1 for x, y in zip(path, path[1:]))
    if set(cert) != {"cut"}:
        return False
    cut = set(cert["cut"])
    if start not in cut or target in cut:
        return False
    for x in cut:
        if not legal(x):
            return False
        for i in bits(start):
            for j in bits(target):
                if x & i and not x & j:
                    y = x - i + j
                    if legal(y) and y not in cut:
                        return False
    return True


def independent_by_xor(cols, mask):
    """Second method for checking witnesses, without elimination."""
    span = {0}
    for bit in bits(mask):
        x = cols[bit.bit_length()-1]
        if x in span:
            return False
        span |= {v ^ x for v in span}
    return True


def run(cols, start=None):
    full = (1 << len(cols)) - 1
    legal = pair_oracle(cols)

    @cache
    def check_pair(x):
        return (0 <= x <= full and x.bit_count()*2 == len(cols)
                and independent_by_xor(cols, x)
                and independent_by_xor(cols, full ^ x))

    if start is not None:
        result = solve(full, start, legal)
        if not verify(full, start, check_pair, result):
            raise RuntimeError("failed witness check")
        return {"start": start, **result}

    # Check one orientation of each pair. Complementing all states proves
    # the reverse orientation as well.
    count = 0
    split_counts = Counter()
    for rest in combinations(range(1, len(cols)), len(cols)//2 - 1):
        x = 1 + sum(1 << i for i in rest)
        if legal(x) != check_pair(x):
            raise RuntimeError("basis tests disagree")
        if not legal(x):
            continue
        cert = solve(full, x, legal)
        if not verify(full, x, check_pair, cert):
            raise RuntimeError("failed witness check")
        if "cut" in cert:
            return {"start": x, **cert}
        count += 1
        split_counts[sum((x >> i & 3) in (1, 2) for i in range(0, len(cols), 2))] += 1
    return {"pairs_checked": count, "by_adjacent_pairs_split": dict(split_counts)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path, nargs="?", default=Path(__file__).with_name("larson.txt"))
    parser.add_argument("--basis", type=int, nargs="+")
    args = parser.parse_args()
    cols = read_matrix(args.matrix)
    start = None
    if args.basis:
        if len(set(args.basis)) != len(args.basis) or not all(1 <= i <= len(cols) for i in args.basis):
            parser.error("expected distinct labels in range")
        start = sum(1 << (i-1) for i in args.basis)
    result = run(cols, start)
    print(json.dumps(result))
    raise SystemExit(int("cut" in result))
