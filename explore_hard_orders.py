"""Hill-climb over orders of one matroid to maximise the cost of the hybrid
of pivots and circuit rounds (explore_cell_peel.py with HYBRID=1).

    HYBRID=1 nice uv run --no-project python explore_hard_orders.py m steps seed

Matroid: RM((m-1)/2, m).  Start from a hyperplane-tree order.  A move takes
a random label to a random position.  The cost of an order is the hybrid's
charge per label averaged over three fixed algorithm seeds; the final order
is re-measured on five fresh seeds.
"""
import random
import sys

import explore_cell_peel as cp
from explore_sample_basis import greedy, hyperplane_tree, reed_muller


def cost(vecs, order, seeds):
    rank = {e: i for i, e in enumerate(order)}
    total = 0
    for s in seeds:
        rng = random.Random(s)
        stats = {"pivot": 0, "parallel": 0, "circuit": 0}
        winners = set()
        items = list(vecs.items())
        rng.shuffle(items)
        cp.solve(dict(items), rank, rng, stats, winners)
        assert winners == set(greedy(vecs, rank))
        total += sum(stats.values())
    return total / len(seeds) / len(order)


def main():
    m, steps, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    assert cp.HYBRID, "run with HYBRID=1"
    rng = random.Random(seed)
    vecs = reed_muller(m)
    order = hyperplane_tree(m, rng)
    train = (11, 12, 13)
    cur = cost(vecs, order, train)
    print("start (hyperplane tree): %.2f" % cur, flush=True)
    rnd = list(order)
    rng.shuffle(rnd)
    print("random order: %.2f" % cost(vecs, rnd, train), flush=True)
    for step in range(1, steps + 1):
        new = list(order)
        e = new.pop(rng.randrange(len(new)))
        new.insert(rng.randrange(len(new) + 1), e)
        c = cost(vecs, new, train)
        if c >= cur:
            order, cur = new, c
        if step % 200 == 0:
            print("step %5d: %.2f" % (step, cur), flush=True)
    print("final on fresh seeds: %.2f" % cost(vecs, order, (21, 22, 23, 24, 25)))
    rank = {e: i for i, e in enumerate(order)}
    g = set(greedy(vecs, rank))
    runs, prev = 0, None
    for e in order:
        w = e in g
        runs += w != prev
        prev = w
    print("winner/loser runs along the order: %d of %d labels" % (runs, len(order)))


if __name__ == "__main__":
    main()
