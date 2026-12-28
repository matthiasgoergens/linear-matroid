"""Check all one-block local maxima on random binary matroids.

Run with python3 scripts/check_local_cut.py. The full priority order is used as
an oracle for testing. No comparison bound is inferred from this script.
"""
from random import Random

from check_boundary import greedy


def check(columns, blocks, order):
    def solve(contracted, available):
        return greedy(columns, contracted, (x for x in order if x in available))

    count = len(blocks)
    full = (1 << count) - 1
    ground = set(order)
    optimum = solve((), ground)
    unions = [set().union(*(b for i, b in enumerate(blocks) if mask >> i & 1))
              for mask in range(full + 1)]
    ranks = [len(greedy(columns, (), side)) for side in unions]
    score = [ranks[m] + ranks[full ^ m] for m in range(full + 1)]
    checked = tight = 0
    # Complementary masks describe the same cut.
    for mask in range(1 << (count - 1)):
        if any(score[mask ^ (1 << i)] > score[mask] for i in range(count)):
            continue
        checked += 1
        overlap = score[mask] - len(optimum)
        certified = set()
        primal = set()
        dual = set()
        for side in (mask, full ^ mask):
            target = unions[side]
            contracted = ground - target
            pool = set()
            for i, block in enumerate(blocks):
                if side >> i & 1:
                    local = solve(contracted, block)
                    assert len(local) <= ranks[side] - ranks[side ^ (1 << i)]
                    # Complement a primal solve in the opposite context.
                    other = block - solve(target - block, block)
                    assert len(local) + len(other) <= len(block)
                    dual.update(other)
                    pool.update(local)
            primal.update(pool)
            assert len(pool) <= ranks[side]
            winners = solve(contracted, pool)
            assert winners == solve(contracted, target)
            assert winners <= optimum
            assert len(pool - winners) <= overlap
            tight += int(0 < overlap == len(pool - winners))
            certified.update(winners)
        assert len(primal) + len(dual) <= len(order)
        for pool, answer in ((primal, optimum), (dual, ground - optimum)):
            assert len(answer - pool) <= overlap
            if len(pool) <= len(answer):
                # Pad without inspecting weights.
                prediction = pool | set(sorted(ground - pool)[:len(answer) - len(pool)])
                assert len(prediction) == len(answer)
                assert len(answer - prediction) <= overlap
        assert len(optimum - certified) == overlap
        assert solve(certified, ground - certified) == optimum - certified
    assert checked
    return checked, tight


def main(trials=3000):
    rng = Random(42719)
    cuts = tight = 0
    for _ in range(trials):
        n = rng.randrange(1, 31)
        dimension = rng.randrange(n + 1)
        columns = [rng.getrandbits(dimension) for _ in range(n)]
        count = rng.randint(1, min(7, n))
        blocks = [{i} for i in range(count)]
        for x in range(count, n):
            rng.choice(blocks).add(x)
        order = rng.sample(range(n), n)
        c, t = check(columns, blocks, order)
        cuts += c
        tight += t
    print(f"{trials} instances, {cuts} local cuts, "
          f"{tight} sides tight at positive overlap")


if __name__ == "__main__":
    main()
