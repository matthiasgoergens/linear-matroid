"""Integrate exactly over both sets of coins on small overlapping batches."""
from itertools import permutations
from check_batch_repair import scan
from check_count_repair import initial, multiplicities, subsets
from check_square_repair import repair


def check(ranks, order, s):
    n, m = len(order), len(ranks)
    answers = [scan(r, set(), order) for r in ranks]
    counts = multiplicities(answers, n)
    cap = [sum(r({x}) for r in ranks) for x in range(n)]
    copies = initial(cap)
    v = len(copies)
    sequence = sorted(copies, key=lambda c: (order.index(c[0]), c[1]))
    covers = [(sum(r(a) for r in ranks), {c for c in copies if c[0] in a})
              for a in subsets(set(order))]
    table = {a: min(f+len(a-b) for f, b in covers) for a in subsets(copies)}

    def rank(a):
        return table[frozenset(a)]

    cost = 0
    for sample in subsets(set(range(m))):
        sample_cost = sum(sum(ranks[i]({x}) for x in order) for i in sample)
        forecast = initial([s*t for t in multiplicities([answers[i] for i in sample], n)]) & copies
        k = len(forecast ^ initial(counts))
        bill = 0
        for mask in subsets(copies):
            sizes = []
            out = repair(rank, sequence, forecast, [mask],
                         lambda grounds, *_: sizes.extend(map(len, grounds)))
            assert out == initial(counts)
            bill += sum(sizes)*(s-1)**(v-len(mask))
        assert s*bill <= (2*v + 2*s*s*k)*s**v
        cost += (sample_cost*s**v + bill)*(s-1)**(m-len(sample))
    assert s*cost <= (4*v + s**5*n)*s**(v+m)
    return 2**(v+m)


if __name__ == '__main__':
    batches = [
        [lambda a: min(1, len(a)), lambda a: min(2, len(a))],
        [lambda a, x=x: min(1, len(a-{x})) for x in range(3)],
        [lambda a: int(0 in a)+int(bool(a & {1, 2})), lambda a: min(1, len(a))]]
    print(sum(check(batch, order, s) for batch in batches
              for order in permutations(range(3)) for s in [2, 3]), 'joint masks')
