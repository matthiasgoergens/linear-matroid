"""Check the wheel example by exhaustive ideal enumeration."""
from check_exchange_components import binary, check, ideals, bits


def wheel(m):
    spokes = [1 << i for i in range(m)]
    neighbours = spokes[1:] + spokes[:1]
    rank = binary(spokes + [a | b for a, b in zip(spokes, neighbours)])
    pred = [0]*m + neighbours
    pairs = {x | (x << m) for x in spokes}
    for s in ideals(pred, (1 << (2*m)) - 1):
        assert rank[s] == sum(bool(s & pair) for pair in pairs)
    count, _ = check(rank, pred, pairs)
    # Independently orient all remaining pair comparisons. Acyclic
    # orientations are exactly the attainable output choices.
    for choice in range(1 << m):
        before = pred.copy()
        for i, x in enumerate(spokes):
            if choice & x:
                before[i] |= x << m
            else:
                before[i+m] |= x
        remaining = (1 << (2*m)) - 1
        while remaining:
            free = sum(x for x in bits(remaining)
                       if not (before[x.bit_length()-1] & remaining))
            if not free:
                break
            remaining ^= free
        assert bool(remaining) == (choice == (1 << m) - 1)
    return count


if __name__ == "__main__":
    for size in range(2, 8):
        print(size, wheel(size), 'orders checked via ideal DAG')
