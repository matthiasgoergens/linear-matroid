"""Check the delayed solve accounting on abstract binary trees, without rank assumptions."""
from collections import Counter
from random import Random


def exhaustive(limit, t):
    # For each leaf count and (range, survivors), maximise charged work
    # minus eight times the qualifying range loss over every legal history.
    dp = [None, {(0, 0): 0, (1, 0): 0, (1, 1): 0}]
    for n in range(2, limit + 1):
        # Future costs use only the sums of child ranges and child outputs.
        inputs = {}
        for i in range(1, n // 2 + 1):
            for (a, x), left in dp[i].items():
                for (b, y), right in dp[n - i].items():
                    key = a + b, x + y
                    score = left + right
                    if key not in inputs or score > inputs[key]:
                        inputs[key] = score
        out = {}
        for (s, m), score in inputs.items():
            for r in range(s + 1):
                value = score - (8 * (s - r) if s >= t else 0)
                if m > 2 * r:
                    value += m if m >= 4 * t else 0
                    survivors = range(r + 1)
                else:
                    survivors = (m,)
                for live in survivors:
                    key = r, live
                    if key not in out or value > out[key]:
                        out[key] = value
        assert out[0, 0] == 0, (n, t, out[0, 0])  # all-zero tree attains zero
        dp.append(out)


def stress(n, comb, rng):
    """Check all integer thresholds with a single descending sweep."""
    work, loss = Counter(), Counter()

    def merge(left, right, root):
        s, m = left[0] + right[0], left[1] + right[1]
        # Include long stretches of undiminished ranges and solves
        # just over the threshold with maximal survivor counts.
        r = 0 if root else rng.choice((s, s, s, max(0, (m - 1) // 2), rng.randint(0, s)))
        loss[s] += s - r
        if m > 2 * r:
            work[m // 4] += m
            return r, rng.choice((r, rng.randint(0, r)))
        return r, m

    layer = [rng.choice(((0, 0), (1, 0), (1, 1), (1, 1))) for _ in range(n)]
    if comb:
        current = layer[0]
        for i in range(1, n):
            current = merge(current, layer[i], i == n - 1)
    else:
        while len(layer) > 1:
            assert len(layer) % 2 == 0
            layer = [merge(layer[i], layer[i+1], len(layer) == 2)
                     for i in range(0, len(layer), 2)]
        current = layer[0]
    assert current == (0, 0)
    total = budget = 0
    for t in sorted(work.keys() | loss.keys(), reverse=True):
        if t > 0:
            total += work[t]
            budget += 8 * loss[t]
            assert total <= budget, (n, comb, t, total, budget)
    return total


if __name__ == '__main__':
    limit = 32
    for t in range(1, limit // 4 + 1):  # higher thresholds charge nothing
        exhaustive(limit, t)
    print(f'All abstract trees through {limit} leaves passed every threshold')
    rng = Random(236)
    for comb in (False, True):
        charged = sum(stress(2**16, comb, rng) for _ in range(8))
        print(f'8 {"comb" if comb else "balanced"} trees of 65536 leaves passed, '
              f'work above threshold one = {charged}')
