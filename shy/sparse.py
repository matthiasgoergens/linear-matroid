"""Heap evaluation via sparse local ranks, with no exact block simulation."""
if __package__:
    from .shy import _Key, _contract, _local
else:
    from shy import _Key, _contract, _local


def _select(keys, grows, queries):
    """Queries are (is_survivor, one_based_ascending_rank).

    At a pivot use two scalar threshold runs. Evaluate the counts
    globally within the block and narrow only the candidate interval.
    """
    result = {}
    if not queries:
        return result
    stack = [(list(range(len(keys))), set(queries))]
    while stack:
        candidates, requests = stack.pop()
        pivot = candidates[len(candidates)//2]
        left, right = [], []
        signs = []
        lo = hi = count = 0
        for i, (x, g) in enumerate(zip(keys, grows)):
            less = i != pivot and x < keys[pivot]
            signs.append(less)
            count += less
            lo += less
            hi += less or i == pivot
            if not g:
                lo = max(0, lo-1)
                hi = max(0, hi-1)
        for i in candidates:
            if i != pivot:
                (left if signs[i] else right).append(i)
        lt = (count-lo, lo)
        le = (count+1-hi, hi)
        lower, upper = set(), set()
        for query in requests:
            side, rank = query
            if rank <= lt[side]:
                lower.add(query)
            elif rank > le[side]:
                upper.add(query)
            else:
                result[query] = pivot
        if lower:
            stack.append((left, lower))
        if upper:
            stack.append((right, upper))
    return result


def _compress_sparse(keys, grows, width=512):
    reps, bits, witnesses = [], [], []
    for start in range(0, len(keys), width):
        block = keys[start:start+width]
        flags = grows[start:start+width]
        f = sum(flags)
        d = len(flags)-f
        groups = []
        for side, size, ranks in [(False, d, range(d, 0, -16)),
                                  (True, f, range(16, f+1, 16))]:
            for rank in ranks:
                groups.append([(side, j) for j in range(rank, min(rank+4, size+1))])
        answers = _select(block, flags, [q for group in groups for q in group])
        for group in groups:
            items = [start+answers[q] for q in group]
            reps.append(items[0])
            bits.append(group[0][0])
            witnesses.append(items)
    return reps, bits, witnesses


def _solve(keys, grows):
    n = len(keys)
    if n <= 512:
        return _local(keys, grows)
    if 2*sum(grows) < n:
        complement = _solve([x.flip() for x in reversed(keys)],
                            [not g for g in reversed(grows)])
        return [not b for b in reversed(complement)]
    reps, bits, witnesses = _compress_sparse(keys, grows)
    chosen = _solve([keys[i] for i in reps], bits)
    cert = [False]*n
    for group, take in zip(witnesses, chosen):
        if take:
            for i in group:
                cert[i] = True
    rest = [i for i, fixed in enumerate(cert) if not fixed]
    assert 64*(len(reps)+len(rest)) <= 63*n
    ans = _solve([keys[i] for i in rest], _contract(grows, cert))
    for i, take in zip(rest, ans):
        cert[i] = take
    return cert


def survivors(values, grows):
    if len(values) != len(grows):
        raise ValueError("one grow bit is required per insertion")
    return _solve([_Key(x, i) for i, x in enumerate(values)], list(map(bool, grows)))
