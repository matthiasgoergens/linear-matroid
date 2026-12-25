"""Reference checks for occurrence-stable batched top-k selection."""
from itertools import product
from random import Random


def key(item):
    # Tests provide (explicit known weight rank, unique occurrence ID).
    return item


def linear_kth(items, k):
    """Deterministic median-of-medians selection (k is 1-indexed)."""
    items = list(items)
    if len(items) <= 5:
        return sorted(items, key=key)[k - 1]
    medians = [sorted(items[i:i + 5], key=key)[len(items[i:i + 5]) // 2]
               for i in range(0, len(items), 5)]
    pivot = linear_kth(medians, (len(medians) + 1) // 2)
    lower = [x for x in items if key(x) < key(pivot)]
    equal = [x for x in items if key(x) == key(pivot)]
    upper = [x for x in items if key(x) > key(pivot)]
    if k <= len(lower):
        return linear_kth(lower, k)
    if k <= len(lower) + len(equal):
        return pivot
    return linear_kth(upper, k - len(lower) - len(equal))


def kth(items, k, D, rng):
    """Return 1-indexed kth item using sampled bracketing and exact fallback."""
    items = list(items)
    L = len(items)
    if not 1 <= k <= L:
        raise ValueError((k, L))
    S = D ** 3
    if L <= S:
        # The small-row reference uses all pair directions to order items.
        return sorted(items, key=key)[k - 1]
    sample = sorted((items[rng.randrange(L)] for _ in range(S)), key=key)
    center = (k * S + L - 1) // L
    radius = 2 * D ** 2
    low = None if center - radius < 1 else sample[center - radius - 1]
    high = None if center + radius > S else sample[center + radius - 1]
    below = [x for x in items if low is not None and key(x) < key(low)]
    inside = [x for x in items
              if (low is None or key(x) >= key(low)) and
              (high is None or key(x) <= key(high))]
    before = len(below)
    if before < k <= before + len(inside):
        return linear_kth(inside, k - before)
    return linear_kth(items, k)


def bucket_keep(row, k, D, rng, buckets=None):
    """Stage 1 for one row; optional bucket IDs make exhaustive tests easy."""
    row = list(row)
    if k <= 0 or not row:
        return []
    B = 2 * k
    if buckets is None:
        buckets = [rng.randrange(B) for _ in row]
    assert len(buckets) == len(row) and all(0 <= b < B for b in buckets)
    groups = [[] for _ in range(B)]
    for x, b in zip(row, buckets):
        groups[b].append(x)
    minima = [min(g, key=key) for g in groups if g]
    if len(minima) < k:
        return row
    pivot = kth(minima, k, D, rng)
    return [x for x in row if key(x) <= key(pivot)]


def select_row(row, k, D, rng):
    retained = bucket_keep(row, k, D, rng)
    take = min(k, len(retained))
    if take == 0:
        return []
    pivot = kth(retained, take, D, rng)
    return [x for x in retained if key(x) <= key(pivot)]


def select_rows(rows, k, D, rng):
    return [select_row(row, k, D, rng) for row in rows]


def exact_row(row, k):
    return sorted(row, key=key)[:k]


def check_expectations():
    cases = 0
    for k in (1, 2):
        B = 2 * k
        for L in range(0, 7):
            items = [(i, i) for i in range(L)]
            total = B ** L
            retained_sum = 0
            for assignment in product(range(B), repeat=L):
                retained_sum += len(bucket_keep(items, k, 2, Random(0), assignment))
            assert retained_sum <= 2 * k * total, (L, k, retained_sum, total)
            cases += 1
    return cases


def main():
    rng = Random(501927)
    expectation_cases = check_expectations()
    tested = 0
    for _ in range(500):
        n = rng.randrange(1, 10)
        rows = []
        next_id = 0
        for _ in range(n):
            row = []
            for _ in range(rng.randrange(0, 35)):
                label = rng.randrange(5)  # frequent equal-weight occurrences
                row.append((label, next_id))
                next_id += 1
            rows.append(row)
        k = rng.randrange(0, 12)
        D = rng.randrange(2, 5)
        got = select_rows(rows, k, D, rng)
        expected = [exact_row(row, k) for row in rows]
        assert [sorted(r) for r in got] == expected, (rows, k, D, got, expected)
        tested += 1
    # Repeated labels and overlapping occurrences across rows are explicit.
    rows = [[(1, 0), (1, 2), (0, 4), (1, 6)],
            [(1, 1), (1, 3), (0, 5), (2, 7)], []]
    assert [sorted(r) for r in select_rows(rows, 2, 2, rng)] == [exact_row(r, 2) for r in rows]
    long_row = [(rng.randrange(9), i) for i in range(600)]
    assert sorted(select_row(long_row, 287, 5, rng)) == exact_row(long_row, 287)
    for k in (1, 30, 600):
        for D in (7, 8):
            assert sorted(select_row(long_row, k, D, rng)) == exact_row(long_row, k)
    print(f"passed {tested + 1} randomized/overlap cases and "
          f"{expectation_cases} exhaustive bucket expectations")


if __name__ == '__main__':
    main()
