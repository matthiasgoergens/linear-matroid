"""Check the capacitated leave-one-out proof and arbitrary middle copies."""
from random import Random


def masks(n):
    return range(1 << n)


def pilot(rows, caps, sample):
    # Maximise the inclusion vector lexicographically with key zero first.
    images = {0}
    for i, row in enumerate(rows):
        if sample >> i & 1:
            for _ in range(caps[i]):
                images |= {a | 1 << x for a in images for x in row}
    return max(images, key=lambda a: tuple(a >> x & 1 for x in range(4)))


def check_sample(rng):
    rows = [sorted({i} | {x for x in range(4) if rng.randrange(2)}) for i in range(3)]
    caps = [rng.randint(1, 3) for _ in rows]
    answer = [pilot(rows, caps, s) for s in masks(3)]
    for hidden in masks(4):
        good = [i for i, row in enumerate(rows)
                if sum(x < i and not (hidden >> x & 1) for x in row) < caps[i]]
        loss = paid = 0
        for s, f in enumerate(answer):
            missed = [i for i in good if i not in
                      [x for x in rows[i] if not (f >> x & 1)][:caps[i]]]
            sample_miss = [i for i in good if s >> i & 1 and not (f >> i & 1)]
            assert len(sample_miss) <= (f & hidden).bit_count()
            for i in missed:
                assert f >> i & 1 or not (answer[s | 1 << i] >> i & 1)
            loss += len(missed)
            paid += f.bit_count() + 2*(f & hidden).bit_count()
        assert loss <= paid


def check_middle(rng):
    cols = [rng.randrange(8) for _ in range(4)]
    independent = {0}
    for s in masks(4):
        span = {0}
        for i, a in enumerate(cols):
            if s >> i & 1:
                span |= {x ^ a for x in span}
        if len(span) == 1 << s.bit_count():
            independent.add(s)
    order = rng.sample(range(12), 12)
    basis = set()
    for x in order:
        trial = basis | {x}
        counts = [sum(y // 3 == i for y in trial) for i in range(4)]
        if all(sum(counts[i] for i in range(4) if s >> i & 1) <=
               s.bit_count() + max(t.bit_count() for t in independent if t & s == t)
               for s in masks(4)):
            basis = trial
    groups = [[x for x in order if x // 3 == i] for i in range(4)]
    guess = {g[0] for g in groups}
    old = 0
    for x in sorted((g[1] for g in groups), key=order.index):
        if old | 1 << (x // 3) in independent:
            old |= 1 << (x // 3)
            guess.add(x)
    assert basis == guess


if __name__ == "__main__":
    rng = Random(171695)
    for _ in range(1000):
        check_sample(rng)
        check_middle(rng)
    print("128000 sampled/hidden patterns and 1000 middle-copy instances passed")
