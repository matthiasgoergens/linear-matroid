"""Check three-corner compression and deterministic certificates on paths.

Run python3 -B scripts/check_two_heap_path.py. Smaller integer labels are cheaper.
W and D insert fresh classes, + promotes a count of losers, - caps winners.
Sorted scans give independent controls. No recursive solver is needed.
"""
from random import Random


def run(program, key=None):
    w, d = set(), set()
    for op, arg in program:
        if op == 'W':
            w.update(arg)
        elif op == 'D':
            d.update(arg)
        elif op == '+':
            moved = set(sorted(d, key=key)[:arg])
            w.update(moved)
            d -= moved
        else:
            assert op == '-'
            moved = set(sorted(w, key=key)[arg:])
            d.update(moved)
            w -= moved
    return w, d


def compress(nw, nd, path):
    """Use only the incoming sizes and the order among local arrivals."""
    local = sorted(x for op, batch in path if op in 'WD' for x in batch)
    high = max(local, default=0) + 1

    def corner(early_w, early_d):
        w = range(-nw-nd, -nd) if early_w else range(high, high+nw)
        d = range(-nd, 0) if early_d else range(high+nw, high+nw+nd)
        chosen, _ = run([('W', w), ('D', d)] + path)
        return set(local) & chosen, sum(x < 0 for x in chosen)

    b, b0 = corner(False, False)
    a, a0 = corner(False, True)
    c, c0 = corner(True, True)
    assert c <= a <= b and b0 == 0
    assert 0 <= a0 <= nd and 0 <= c0 <= nw + a0
    return [('W', sorted(a-c)), ('D', sorted(b-a)), ('+', a0), ('-', c0),
            ('W', sorted(c)), ('D', sorted(set(local)-b))]


def check_thresholds(nw, nd, path, summary):
    """All possible prefix counts of incoming W, incoming D and local labels."""
    local = sorted(x for op, batch in path if op in 'WD' for x in batch)

    def evaluate(ops, x, y, prefix):
        t = x + y
        for op, arg in ops:
            if op in 'WD':
                count = len(set(arg) & prefix)
                t += count
                if op == 'W':
                    x += count
            elif op == '+':
                x = min(t, x+arg)
            else:
                x = min(x, arg)
        return x

    for i in range(len(local)+1):
        prefix = set(local[:i])
        for x in range(nw+1):
            for y in range(nd+1):
                assert evaluate(path, x, y, prefix) == evaluate(summary, x, y, prefix)
    return (nw+1)*(nd+1)*(len(local)+1)


def certificate(program, g):
    """Check one grouped solve and the windows it certifies."""
    truth, lost = run(program)
    real = truth | lost
    next_dummy = max(real, default=-1)+1
    padded, rounded, sample = [], [], []
    groups, windows = {}, {}
    n = rank = approx = gates = classes = 0
    for op, arg in program:
        if op in 'WD':
            assert arg == sorted(arg)
            classes += bool(arg)
            stop = next_dummy + (-len(arg)) % g
            batch = arg + list(range(next_dummy, stop))
            next_dummy = stop
            padded.append((op, batch))
            rounded.append((op, batch))
            sample.append((op, batch[::g]))
            for i in range(0, len(batch), g):
                groups[batch[i]] = batch[i:i+g]
                windows[batch[i]] = batch[max(0, i-g+1):i+1]
            n += len(batch)
            if op == 'W':
                rank += len(batch)
                approx += len(batch)
        else:
            gates += 1
            padded.append((op, arg))
            if op == '+':
                rank = min(n, rank+arg)
                move = arg//g*g
                approx = min(n, approx+move)
                rounded.append((op, move))
                sample.append((op, move//g))
            else:
                move = max(0, rank-arg)
                rank -= move
                approx = max(0, approx - (move+g-1)//g*g)
                rounded.append((op, approx))
                sample.append((op, approx//g))
            assert 0 <= rank-approx <= gates*(g-1)
    assert run(padded)[0] & real == truth
    proxy = {x: (r, x) for r in groups for x in groups[r]}
    exact = run(padded, proxy.__getitem__)[0]
    reps = run(sample)[0]
    expanded = {x for r in reps for x in groups[r]}
    assert run(rounded, proxy.__getitem__)[0] == expanded
    assert expanded <= exact and len(expanded) == approx
    assert reps <= truth
    marked = {x for r in reps for x in windows[r]}
    assert marked <= truth
    assert len(truth - marked) <= (classes+gates)*(g-1)
    return len(marked), len(truth)


def trial(rng, small):
    limit = 4 if small else 36
    nw, nd = rng.randrange(limit+1), rng.randrange(limit+1)
    chunks = []
    n = nw + nd
    for _ in range(1 if small else rng.randrange(1, 6)):
        ops = []
        for _ in range(rng.randrange(7 if small else 21)):
            op = rng.choice('WD+-')
            if op in 'WD':
                count = rng.randrange(limit+1)
                ops.append((op, list(range(n, n+count))))
                n += count
            else:
                ops.append((op, rng.randrange(n+3)))
        chunks.append(ops)
    keys = rng.sample(range(n), n)
    initial = [('W', sorted(keys[:nw])), ('D', sorted(keys[nw:nw+nd]))]
    full, packed = initial.copy(), initial.copy()
    checks = 0
    for chunk in chunks:
        path = [(op, sorted(keys[x] for x in arg) if op in 'WD' else arg)
                for op, arg in chunk]
        summary = compress(nw, nd, path)
        if small:
            checks += check_thresholds(nw, nd, path, summary)
        full.extend(path)
        packed.extend(summary)
        w, d = run(full)
        assert (w, d) == run(packed)
        nw, nd = len(w), len(d)
    return checks, certificate(packed, rng.choice((2, 3, 4, 8, 16)))


if __name__ == '__main__':
    rng = Random(61871)
    results = [trial(rng, i < 2000) for i in range(5000)]
    print(f'{len(results)} random paths, {sum(n for n, _ in results)} threshold tests, '
          f'{sum(m for _, (m, r) in results)} of {sum(r for _, (m, r) in results)} '
          'winners certified, all checks passed')
