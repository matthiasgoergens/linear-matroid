"""Exercise the offline scan. Use naive maxima, charge batch sizes separately."""
from itertools import permutations, product
from random import Random


def scan(n, rank, key, k):
    basis, events, log = set(), [], []
    i = charge = 0
    while i < n:
        start = events[-k] if len(events) >= k else 0
        width = max(1, i - start)
        while i < n:
            trial = basis.copy()
            batch = []
            for x in range(i, min(n, i + width)):
                if rank(trial | {x}) > len(trial):
                    trial.add(x)
                    batch.append((x, None))
                else:
                    circuit = {x} | {b for b in trial
                                     if rank(trial - {b} | {x}) == len(trial)}
                    batch.append((x, circuit))
            charge += len(batch) + len({b for _, c in batch if c
                                        for b in c if b >= start})
            answers = [max((b for b in c if b >= start), key=key) if c else None
                       for _, c in batch]
            for (x, c), b in zip(batch, answers):
                log.append((c, b, start))
                i += 1
                if b is None:
                    basis.add(x)
                elif b != x:
                    basis.remove(b)
                    basis.add(x)
                    events.append(x)
                    break
            else:
                width *= 2
                continue
            break
    assert charge <= 10 * (k + 1) * n
    # One final batch over the full circuits, including all ignored labels.
    audit = [max(c, key=key) if c else None for c, _, _ in log]
    for x, (true, (_, guess, start)) in enumerate(zip(audit, log)):
        if true != guess:
            assert true < start
            return x, start, true
    return [b for _, b, _ in log]


def check(cols, weights):
    def rank(s):
        span = {0}
        for x in s:
            span |= {y ^ cols[x] for y in span}
        return len(span).bit_length() - 1
    n = len(cols)
    key = weights.__getitem__
    old, history, events = set(), [], []
    required = 1
    for x in range(n):
        new = set()
        for y in sorted(range(x + 1), key=key):
            if rank(new | {y}) > len(new):
                new.add(y)
        if old - new:
            b, = old - new
            required = max(required, 1 + sum(t > b for t in events))
            events.append(x)
        else:
            b = None if x in new else x
        history.append(b)
        old = new
    deficit = [rank(range(t)) - len(old.intersection(range(t))) for t in range(n+1)]
    assert (max(deficit) <= 1) == (required == 1)
    for k in {1, 2, required}:
        result = scan(n, rank, key, k)
        if k >= required:
            assert result == history
        else:
            x, start, b = result
            assert history[x] == b and deficit[start] >= 2
    return required


if __name__ == '__main__':
    rng = Random(71289)
    cases = [check(cols, w) for cols in product(range(4), repeat=4)
             for w in permutations(range(4))]
    for _ in range(1000):
        n = rng.randrange(5, 17)
        cases.append(check([rng.randrange(64) for _ in range(n)],
                           rng.sample(range(n), n)))
    print(len(cases), 'cases,', cases.count(1), 'width at most one, maximum k', max(cases))
