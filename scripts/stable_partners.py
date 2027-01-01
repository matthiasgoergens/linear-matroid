"""Check stable partners on ordered binary bases. Small-instance proof audit."""
from itertools import permutations, product


def extend(span, v):
    return span | {x ^ v for x in span}


def check(old):
    q = len(old)
    n = 1 << q
    full = n - 1
    masks = range(n)
    rows = range(q)
    span = [{0}]
    for v in old:
        span.append(extend(span[-1], v))
    if len(span[-1]) < n:
        return False

    # W(s) after contracting the coordinate complement.
    def projection(s):
        space = {0}
        answer = 0
        for j, v in enumerate(old):
            if v & s not in space:
                space = extend(space, v & s)
                answer |= 1 << j
        return answer

    w = list(map(projection, masks))
    total = sum((w[s] & w[full ^ s]).bit_count() for s in masks)
    nominations = [[(w[s] ^ w[s ^ (1 << i)]).bit_length() - 1
                    for i in rows] for s in masks]
    votes = [[sum(h[i] == j for h in nominations) for j in rows] for i in rows]
    assert n*n*q - sum(v*v for row in votes for v in row) <= 3*n*total
    modal = {(i, j) for i in rows for j in rows if 2*votes[i][j] > n}
    pair = next(p for p in permutations(rows) if all(p[i] == j for i, j in modal))
    loss = sum(n - votes[i][pair[i]] for i in rows)
    assert loss <= 6*total
    for s in masks:
        image = sum(1 << pair[i] for i in rows if s >> i & 1)
        assert n*(image & ~w[s]).bit_count() <= loss

    # Worst miss count over all interleavings preserving old order.
    # A miss occurs when greedy rejects the earlier endpoint of a pair.
    dp = [[0]*n for _ in range(q+1)]
    for j in range(q+1):
        for taken in masks:
            space = {x & ~taken for x in span[j]}
            cur = dp[j][taken]
            if j < q:
                wrong = old[j] & ~taken in space and not (taken >> pair.index(j) & 1)
                dp[j+1][taken] = max(dp[j+1][taken], cur + wrong)
            for i in rows:
                if taken >> i & 1:
                    continue
                nxt = taken | (1 << i)
                wrong = 1 << i in space and pair[i] >= j
                dp[j][nxt] = max(dp[j][nxt], cur + wrong)
    assert total <= 2*n*dp[q][full]
    assert n*dp[q][full] <= 9*loss
    return True


if __name__ == "__main__":
    for rank in range(1, 5):
        count = sum(check(b) for b in product(range(1, 1 << rank), repeat=rank))
        assert count == (1, 6, 168, 20160)[rank-1]
        print(f"rank {rank}: checked {count} ordered bases")
