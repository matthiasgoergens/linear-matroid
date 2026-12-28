"""Check random block contexts, including every block mask on each instance."""
from random import Random

from check_boundary import greedy


def check(rank, extras, blocks, order):
    cols = [1 << i for i in range(rank)] + extras
    basis = set(range(rank))
    outsiders = set(range(rank, len(cols)))

    def solve(fixed, active):
        return greedy(cols, fixed, (x for x in order if x in active))

    optimum = solve(set(), basis | outsiders)
    contexts = []
    for mask in range(1 << len(blocks)):
        chosen = set().union(*(block for i, block in enumerate(blocks)
                               if mask & (1 << i)))
        forced = basis - chosen
        f = forced | solve(forced, (basis & chosen) | (outsiders - chosen))
        assert len(f) == rank
        contexts.append((chosen, f))

    total_z = total_k = total_error = 0
    for mask, (chosen, f) in enumerate(contexts):
        k = len(f - basis)
        fixed = f & (chosen | outsiders)
        fixed_optimum = fixed | solve(fixed, (basis | outsiders) - chosen - fixed)
        assert len(optimum - fixed_optimum) <= len(chosen) + k
        prediction = set()
        side = (basis | outsiders) - chosen
        basic = solve(basis & chosen, side)
        expanded = solve(f & chosen, side)
        assert basic <= expanded
        assert len(expanded - basic) == k
        complement = contexts[len(contexts)-1-mask][1]
        other = len(complement - basis)
        assert len(basic - optimum) <= other
        z_sum = 0
        for i, block in enumerate(blocks):
            if mask & (1 << i):
                continue
            rows = block & basis
            contracted = f - rows
            local = solve(contracted, block - fixed)
            assert len(local) == len(rows)
            prediction.update(local)
            external = outsiders - chosen - block - f
            z = len(solve(contracted, rows | external) & external)
            assert len(local - fixed_optimum) <= z
            enlarged = contexts[mask | (1 << i)][1]
            assert z <= len(rows - enlarged) + len(f & block & outsiders)
            z_sum += z

        assert len(prediction) == len(basic)
        assert len(prediction - expanded) <= z_sum
        assert len(prediction - basic) <= k + z_sum
        assert len(prediction - optimum) <= other + k + z_sum
        total_error += len(prediction - optimum)
        total_z += z_sum
        total_k += k
    # At fair block coins the enlarged-context charges sum to total_k.
    assert total_z <= 2 * total_k
    assert total_error <= 4 * total_k
    return len(contexts)


if __name__ == '__main__':
    rng = Random(982351)
    masks = 0
    for r in range(1, 10):
        masks += check(r, [(1 << r) - 1] * r, [{i, i+r} for i in range(r)],
                       list(range(r, 2*r)) + list(range(r)))
    for _ in range(1000):
        r = rng.randrange(1, 10)
        extras = [rng.randrange(1 << r) for _ in range(rng.randrange(1, 11))]
        n = r + len(extras)
        labels = rng.sample(range(n), n)
        cuts = sorted(rng.sample(range(1, n), rng.randrange(min(n, 7))))
        blocks = [set(labels[a:b]) for a, b in zip([0] + cuts, cuts + [n])]
        masks += check(r, extras, blocks, rng.sample(range(n), n))
    print(f'Passed {masks} block masks on 1000 random and 9 all-ones instances')
