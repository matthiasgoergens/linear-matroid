"""Run python3 -B scripts/check_soft_two.py from the project root."""
from random import Random
from two_sided import Node, evaluate
from check_two_sided import tree
from soft_two import SoftSolver, StaticSoftHeap, soft_sample, scan


class EarlyReports:
    """Adversarial legal reports. Reveal the largest labels first."""
    def __init__(self, xs, key):
        self.hard = sorted(xs, key=key)
        self.extra = len(xs)//64
        self.i = 0

    def extract(self):
        i = self.i
        self.i += 1
        report = self.hard[i:i+1] if i < len(self.hard)-self.extra else []
        if not i and self.extra:
            report = self.hard[-self.extra:][::-1] + report
        return self.hard[i], report


def test():
    rng = Random(957)
    for n in [1, 2, 63, 64, 65, 128, 193, 1024]:
        xs = list(range(n))
        rng.shuffle(xs)
        heap = StaticSoftHeap(xs, int)
        reported, popped = set(), set()
        total = 0
        for i in range(n):
            x, batch = heap.extract()
            assert x not in popped and not reported.intersection(batch)
            popped.add(x)
            reported.update(batch)
            total += max(0, len(batch)-1)
            assert reported == popped.union(heap.raised)
            assert set(range(i+1)) <= reported and len(reported) <= i+1+n//64
        if n >= 64:
            assert total > heap.error
    print("8 drains checked at every prefix")
    for factory in (StaticSoftHeap, EarlyReports):
        for i in range(120):
            n = rng.randrange(1, 501)
            xs = list(range(n))
            rng.shuffle(xs)
            t = tree(rng, xs) if i%2 else Node((), tuple(xs), rng.randrange(n+1))
            batches = []
            small = soft_sample(t, int, batches, factory)
            lost, live, won = evaluate(small, int)
            marked = scan(batches, set(live+won), int)
            assert marked <= set(evaluate(t, int)[0])
            assert 4*len(lost) <= len(marked)+3*len(batches)+n//64
        for n in (2049, 4800):
            w = [rng.randrange(64) for _ in range(n)]
            xs = list(range(n))
            rng.shuffle(xs)
            for t in (tree(rng, xs), Node((), tuple(xs), n//3, n//4),
                      Node(tuple(Node((), tuple(xs[j:j+300]), 20, 15)
                                 for j in range(0, n, 300)), (), 690, 370)):
                solver = SoftSolver(w, factory)
                assert solver.classify(t) == tuple(map(set, evaluate(t, lambda x: (w[x], x))))
                assert solver.passes
        print(factory.__name__, "120 passes and 6 full classifications checked")


if __name__ == "__main__":
    test()
