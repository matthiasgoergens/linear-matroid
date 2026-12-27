"""Row training and restriction, with exact expectations over training samples."""
from itertools import permutations
from check_batch_repair import scan
from check_packet_greedy import subsets


def trial(rows, order, s):
    answers = [scan(r, set(), order) for r in rows]
    union = set().union(*answers)
    err = pool = 0
    for sample in subsets(set(range(len(rows)))):
        core = set().union(*(answers[i] for i in sample))
        pred = [scan(r, set(), [x for x in order if x in core]) for r in rows]
        misses = sum(len(g-core) for g in answers)
        assert all(g-b == g-core and len(b) <= len(g) for b, g in zip(pred, answers))
        k = sum(len(g ^ b) for g, b in zip(pred, answers))
        assert k <= 2*misses
        mass = (s-1)**(len(rows)-len(sample))
        err += mass*k
        pool += mass*len(core)
    assert err <= 2*s*pool <= 2*s*len(union)*s**len(rows)
    return 2**len(rows)


if __name__ == '__main__':
    rows = [lambda a, x=x: min(1, len(a-{x})) for x in range(5)]
    rows += [lambda a: min(2, len(a)), lambda a: int(0 in a)+int(bool(a & {1, 2}))]
    print(sum(trial(rows, order, s) for order in permutations(range(5))
              for s in (2, 3, 7)), 'training masks passed')
