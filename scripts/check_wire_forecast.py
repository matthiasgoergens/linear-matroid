"""Run from the repository root with python3 -B scripts/check_wire_forecast.py."""
from collections import Counter
from random import Random


def public(menu, book, width):
    # Reads only the published offers, the ledger and one bit per yield.
    marks = [book[e] for _, path in menu for e in path if e in book]
    if not (yield):
        return max(marks, default=0)
    for z, path in menu:
        if any(e in book for e in path):
            continue
        if not (yield):
            return z
        pos = 0
        for _ in range(width):
            pos = 2 * pos + (yield)
        book[path[pos]] = z
    raise AssertionError("no live proposal")


def encode(menu, book, width, price, lo, hi, counts):
    marks = [book[e] for _, path in menu for e in path if e in book]
    if max(marks, default=0) >= lo:
        counts["reuse"] += 1
        return [0]
    bits = [1]
    for z, path in menu:
        if any(e in book for e in path):
            continue
        if z >= lo:
            assert z <= hi
            return bits + [0]
        j = next(j for j, (a, b) in enumerate(path) if price[a] <= z < price[b])
        bits.append(1)
        bits.extend((j >> k) & 1 for k in reversed(range(width)))
        book[path[j]] = z
        counts["cuts"] += 1
        if 0 < j < len(path) - 1:
            counts["interior"] += 1
    raise AssertionError("lost witness")


def run(rng, counts):
    # Generate a directed acyclic graph with hidden monotone prices.
    n = rng.randrange(8, 42)
    price = sorted(rng.sample(range(1, 200), n))
    edges = [(i, j) for i in range(n) for j in range(i+1, n)
             if j == i+1 or rng.random() < 0.08]
    width = (n-2).bit_length()
    book, decoded = {}, {}
    tape_size = 0
    for _ in range(25):
        target = rng.randrange(2, n)
        lo = rng.randint(1, price[target-1])
        hi = rng.randint(price[target], 200)
        menu = []
        for i in range(target):
            # One public route per offer suffices.
            u, path = i, []
            while u < target:
                v = rng.choice([b for a, b in edges if a == u and b <= target])
                path.append((u, v))
                u = v
            z = rng.randint(price[i], hi if i == target-1 else 200)
            menu.append((z, path))
        menu.sort()
        tape = encode(menu, book, width, price, lo, hi, counts)
        tape_size += len(tape)
        reader = public(menu, decoded, width)
        next(reader)
        for j, bit in enumerate(tape):
            try:
                reader.send(bit)
            except StopIteration as stop:
                assert j == len(tape)-1 and lo <= stop.value <= hi
                break
        else:
            raise AssertionError("short tape")
        assert decoded == book
        counts["requests"] += 1
    assert tape_size <= 50 + (1+width)*len(edges)


if __name__ == "__main__":
    rng, totals = Random(2701), Counter()
    for _ in range(1000):
        run(rng, totals)
    assert totals["reuse"] and totals["interior"]
    print(dict(totals))
