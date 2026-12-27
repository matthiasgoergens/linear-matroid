"""Predict a hyperplane-tree order from small sorted samples, then check it.

    nice uv run --no-project python explore_tree_guess.py [m ...]

Implements the argument of FRESH_EYES.md section 16 for the hyperplane-tree
orders on the 2^m points.  At a node whose points form an affine space of
dimension d: sort a random sample of 4d + 8 points, take the affine span of
its cheapest quarter, and if that span is exactly half of the node predict
that it comes first; recurse on both halves.  Small nodes are sorted.  The
predicted order is then checked by comparing neighbours.  Reported:
comparisons per label for the prediction, whether it was exactly right, and
the total including the n - 1 checking comparisons.  The matroid plays no
part: once the whole order is certified the optimum is free.
"""
import math
import random
import sys

from explore_sample_basis import hyperplane_tree


class Counter:
    def __init__(self, rank):
        self.rank, self.n = rank, 0

    def sort(self, xs):
        xs = list(xs)
        if len(xs) > 1:
            self.n += math.ceil(math.log2(math.factorial(len(xs)))) + len(xs)
        return sorted(xs, key=self.rank.get)


def affine_span(points, node):
    p0 = points[0]
    ech = []
    for p in points[1:]:
        v = p ^ p0
        for b in ech:
            v = min(v, v ^ b)
        if v:
            ech.append(v)
            ech.sort(reverse=True)
    out = []
    for x in node:
        v = x ^ p0
        for b in ech:
            v = min(v, v ^ b)
        if not v:
            out.append(x)
    return out


def predict(node, cnt, rng):
    if len(node) <= 16:
        return cnt.sort(node)
    d = round(math.log2(len(node)))
    for attempt in range(20):
        sample = cnt.sort(rng.sample(node, min(len(node), 4 * d + 8)))
        low = affine_span(sample[:max(2, len(sample) // 4)], node)
        if 2 * len(low) == len(node):
            inside = set(low)
            return predict(low, cnt, rng) + predict(
                [x for x in node if x not in inside], cnt, rng)
    return cnt.sort(node)  # give up on this node


def main():
    for m in [int(a) for a in sys.argv[1:]] or [7, 9, 11, 13]:
        n = 1 << m
        rng = random.Random(100 + m)
        order = hyperplane_tree(m, rng)
        cnt = Counter({e: i for i, e in enumerate(order)})
        guess = predict(list(range(n)), cnt, rng)
        print("n = %5d: prediction %.2f per label, exactly right: %s, with check %.2f per label"
              % (n, cnt.n / n, guess == order, (cnt.n + n - 1) / n), flush=True)


if __name__ == "__main__":
    main()
