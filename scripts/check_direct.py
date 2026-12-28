"""Compare the executable Lean two-ended solver with both Python evaluators.

Run lake build LinearMatroid.TwoExecute, then python3 -B scripts/check_direct.py.
The two recursive solvers use different block sizes and local sorting
strategies. Check labels and query budgets, not identical query traces.
"""
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from two_sided import Node, Solver, evaluate


ROOT = Path(__file__).resolve().parents[1]
HEADER = """import LinearMatroid.TwoExecute
open LinearMatroid.Two LinearMatroid.Two.Direct

def numbers (s : String) : List Nat :=
  if s.isEmpty then [] else (s.splitOn ",").map String.toNat!

def meldAll (trees : List Tree) := trees.foldl Tree.join .nil

def check (t : Tree) (weights : String) : IO Unit := do
  let w := (numbers weights).toArray
  let le := fun (x y : Nat) => decide (w[x]! ≤ w[y]!)
  let c := classify t le
  let endTree := if size t == 0 then t else Tree.batch t [] (size t) 0
  let s := solve endTree le
  IO.println s!"[{c.calls},{c.rejected},{c.live},{c.accepted},{s.calls},{s.val}]"
"""


def numbers(xs):
    return '"' + ','.join(map(str, xs)) + '"'


def lean_tree(t):
    children = ','.join(map(lean_tree, t.children))
    return f'(.batch (meldAll [{children}]) (numbers {numbers(t.xs)}) {t.lo} {t.hi})'


def fixtures():
    rng = Random(45703)

    def labels(n):
        return tuple(rng.sample(range(n), n))

    yield 'empty', Node(), []
    yield 'singleton', Node((), (0,), 0, 1), [0]
    # Preserve these inputs and the random seed for before/after query counts.
    yield 'base', Node((), labels(972), 221, 751), [rng.randrange(11) for _ in range(972)]
    yield 'dual', Node((), labels(973), 150, 823), [0]*973

    xs = labels(2083)
    left = Node((), xs[:1000], 65, 124)
    right = Node((), xs[1000:2000], 199, 99)
    yield 'fork', Node((left, right), xs[2000:], 500, 311), [rng.randrange(17) for _ in xs]

    xs = labels(2511)
    t = Node((), xs[:1000], 211, 59)
    for i in range(1000, len(xs), 100):
        chunk = xs[i:i+100]
        side = Node((), chunk[:60], len(chunk)//5, len(chunk)//10)
        t = Node((side, t) if i % 200 else (t, side), chunk[60:], 23, 24)
    yield 'path', t, [rng.randrange(37) for _ in xs]

    # The new block boundary and a tied dual solve just above it.
    yield 'boundary', Node((), labels(4096), 512, 3584), [rng.randrange(11) for _ in range(4096)]
    yield 'dual-recursive', Node((), labels(4097), 150, 3947), [0]*4097

    # Both children exceed 4096 and their join exceeds the 8192 terminal cap.
    xs = labels(8400)
    left = Node((), xs[:4200], 65, 124)
    right = Node((), xs[4200:], 199, 99)
    yield 'large-fork', Node((left, right), (), 500, 311), [rng.randrange(17) for _ in xs]

    # Buffer 4200 additional labels on the path above a large fork. This
    # forces a nonterminal path summary before the root is finished.
    xs = labels(12600)
    t = Node((Node((), xs[:4200], 180, 90), Node((), xs[4200:8400], 90, 180)))
    for i in range(8400, len(xs), 150):
        chunk = xs[i:i+150]
        side = Node((), chunk[:90], 30, 15)
        t = Node((side, t) if i % 300 else (t, side), chunk[90:], 23, 24)
    yield 'large-path', t, [rng.randrange(37) for _ in xs]


def expected(t, w):
    key = lambda x: (w[x], x)
    rejected, live, accepted = (set(bag) for bag in evaluate(t, key))
    # Finishing with minima preserves exactly the accepted labels. Finishing
    # with maxima moves all live labels to the accepted set.
    for finish, winners in [((t.live, 0), accepted), ((0, t.live), live | accepted)]:
        closed = Node((t,), (), *finish) if t.live else t
        solver = Solver(w)
        assert solver.solve(closed) == winners
        assert solver.comparisons <= 8*solver.B*t.n
        assert not solver.fallbacks
        assert bool(solver.passes) == (t.n > solver.B)
    return rejected, live, accepted


def test():
    cases = list(fixtures())
    commands = [f'#eval check {lean_tree(t)} {numbers(w)}' for _, t, w in cases]
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / 'DirectFixtures.lean'
        src.write_text(HEADER + '\n'.join(commands) + '\n')
        result = subprocess.run(['lake', 'env', 'lean', '-s', '65536', str(src)],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout)
            result.check_returncode()
    rows = result.stdout.splitlines()
    assert len(rows) == len(cases), result.stdout
    for (name, t, w), row in zip(cases, rows):
        calls, rejected, live, accepted, closed_calls, winners = json.loads(row)
        assert calls <= 70*t.n and closed_calls <= 35*t.n, name
        truth = expected(t, w)
        for actual, wanted in zip([rejected, live, accepted, winners], (*truth, truth[2])):
            assert len(actual) == len(wanted) and set(actual) == wanted, name
        print(f'{name}: {t.n} labels, {calls} classify queries, {closed_calls} solve queries')


if __name__ == '__main__':
    test()
