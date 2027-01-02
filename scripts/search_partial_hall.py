"""Search the one-sided matching question by finite rank axioms (requires z3-solver)."""
import argparse
import z3 as z


def search(n, full, seconds):
    labels = range(n)
    masks = range(1 << n)
    solver = z.Solver()
    solver.set(timeout=1000 * seconds)
    # Natural order is the second order. The public order consists
    # of its common comparisons with the extension A.
    a = [[z.Bool(f'a{i}_{j}') if i != j else z.BoolVal(False)
          for j in labels] for i in labels]
    targets = [z.Bool(f's{i}') for i in labels]
    avoid = [z.Bool(f'x{i}') for i in labels]
    r = [z.Int(f'r{m}') for m in masks]
    solver.add(r[0] == 0)
    for i in labels:
        for j in labels:
            for k in labels:
                solver.add(z.Implies(z.And(a[i][j], a[j][k]), a[i][k]))
    for m in masks:
        for i in labels:
            if m >> i & 1:
                continue
            mi = m | 1 << i
            solver.add(r[m] <= r[mi], r[mi] <= r[m] + 1)
            for j in range(i):
                if not m >> j & 1:
                    solver.add(r[mi] + r[m | 1 << j] >= r[m] + r[mi | 1 << j])
    for i in labels:
        wins = r[(1 << (i + 1)) - 1] > r[(1 << i) - 1]
        solver.add(z.Implies(avoid[i], wins), z.Implies(targets[i], z.Not(wins)))
        first = z.Bool(f'g{i}') if full else targets[i]
        solver.add(z.Implies(targets[i], first))
        for m in masks:
            if m >> i & 1:
                continue
            gain = r[m | 1 << i] > r[m]
            # Latest and earliest feasible prefixes. Use monotonicity
            # to quantify over all subsets and supersets respectively.
            solver.add(z.Implies(z.And([first] + [z.Not(a[i][j]) for j in labels
                                                 if m >> j & 1]), gain))
            if full:
                solver.add(z.Implies(z.And([z.Not(first)] + [z.Not(a[j][i]) for j in labels
                                                            if not m >> j & 1]), z.Not(gain)))
    for m in masks:
        ideal = z.And([z.Not(a[i][j]) for j in labels if m >> j & 1
                       for i in range(j) if not m >> i & 1])
        free = [z.And([z.Not(a[j][i]) for j in range(i) if not m >> j & 1])
                for i in labels]
        for i in labels:
            if m >> i & 1:
                continue
            for j in range(i):
                if not m >> j & 1:
                    solver.add(z.Implies(
                        z.And(targets[i], avoid[j], a[i][j], ideal, free[i], free[j]),
                        r[m | 1 << i] + r[m | 1 << j] == r[m] + r[m | 1 << i | 1 << j]))
    solver.add(z.Sum([z.If(b, 1, 0) for b in targets + avoid]) > r[-1])
    result = solver.check()
    print(n, 'full' if full else 'partial', result, flush=True)
    if result == z.sat:
        model = solver.model()
        for row in [targets, avoid] + a:
            print([i for i, b in enumerate(row) if z.is_true(model.eval(b))])
        print([model.eval(x) for x in r])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--seconds', type=int, default=120)
    args = parser.parse_args()
    search(args.n, args.full, args.seconds)
