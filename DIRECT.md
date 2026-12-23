# Executable elementary two-ended solver

[DirectDemo.lean](DirectDemo.lean) calls the recursive Lean port of
[Solver.solve](two_sided.py). It needs only the operation tree and a
Boolean comparison oracle on labels. It uses neither soft heaps nor
exhaustive search.

```sh
lake build
lake env lean -s 65536 DirectDemo.lean
python3 -B check_direct.py
```

Here is a complete closed example. The children each insert two labels.
The meld rejects two minima and accepts two maxima.

```lean
import LinearMatroid.TwoExecute
open LinearMatroid Two Two.Direct

def heap : Tree := .batch
  (.join (.batch .nil [0,1] 0 0) (.batch .nil [2,3] 0 0)) [] 2 2
def priority (x : Nat) := [9,1,7,3][x]?.getD 0
#eval (solve heap (fun i j => decide (priority i ≤ priority j))).val
-- [0, 2]
```

For a run large enough to exercise recursion, the demo also melds two
1,024-label subtrees, inserts another 24 labels and empties the result.
It accepts 1,012 labels in 820,831 queries. The count is specific to
these data and this implementation.

## Interfaces and proofs

The following functions live in `LinearMatroid.Two.Direct`. Distinct
occurrences need distinct labels. A comparator answers whether the
first priority is at most the second. Ties go in increasing label order.

| Function | Input and output | Checked theorem | Query bound |
|---|---|---|---|
| [solve](LinearMatroid/TwoExecute.lean) | Closed heap to accepted labels | `solve_correct` | 7,776n |
| [classify](LinearMatroid/TwoExecute.lean) | Arbitrary heap to rejected, live and accepted labels | `classify_correct`, `oracle_correct` | 15,552n |
| [quotas](LinearMatroid/TwoQuotaRun.lean) | Quota tree and feasible size to optimal labels | `quotas_correct` | 7,776n |
| [maximum](LinearMatroid/TwoQuotaRun.lean) | Viable tree to an optimal largest feasible set | `maximum_correct` | 7,776n |
| [flat](LinearMatroid/TwoFlatRun.lean) | Laminar interval rules and feasible size to optimal labels | `flat_oracle`, `flat_signed` | 7,776n |

Use `largest xs rules` for a feasible flat instance of unknown rank.
The functions assume the stated preconditions. For example `solve`
expects an empty final heap. Use `classify` when live elements may remain.
`flat` assumes a feasible size and does not report invalid inputs.
For upper quotas alone set every lower bound to zero.
[buildTree](LinearMatroid/TwoCompileFamily.lean) chooses the largest proper
rule containing the first label, with a singleton fallback, and recurses
on the two parts. This step makes no priority queries.

## Port and proof structure

* [TwoOrder](LinearMatroid/TwoOrder.lean) insertion-sorts each local block.
  Each nonempty insertion step calls the comparator once and adds one
  to the count. [TwoCache](LinearMatroid/TwoCache.lean) indexes the sorted
  labels. The remaining local comparisons inspect cached positions.
  The Python prototype caches individual comparisons on demand instead.
* [TwoWalk](LinearMatroid/TwoWalk.lean) expands the input into binary joins
  and buffers paths with small side trees. The buffer proof bounds both
  local queries and emitted batches. The Lean block size is 972. Python
  defaults to 1,408. Each closed block has at most twice the Lean block
  size, so even insertion sort charges at most 972 queries per label.
* [TwoPack](LinearMatroid/TwoPack.lean) computes the same six classes as
  Python's `pack_path` by evaluating changes in threshold counts at both
  extreme incoming orders. Python explicitly simulates the extremes.
  A terminal with no incoming heap is evaluated directly.
* [TwoPick](LinearMatroid/TwoPick.lean) takes sorted positions 1, 5, 9 and
  so on. Rejection of a representative certifies it and up to three
  preceding neighbours. [TwoDelete](LinearMatroid/TwoDelete.lean) removes
  the marks from the original tree and cancels minimum pops on their
  paths. Python recomputes residual quotas.
* [TwoDirect](LinearMatroid/TwoDirect.lean) runs both recursive calls.
  Internally it records rejections, then complements the mask to return
  the accepted labels. When fewer than half are rejected it dualises
  the tree and reverses the entire comparison, including ties.
  The fuel parameter starts at n. The proof shows each recursive input
  is strictly smaller, so no nonempty input exhausts fuel.

The proof bounds the actual sample size s and residual size r by
8(s+r) ≤ 7n. Hence 972n + 7,776(s+r) ≤ 7,776n. The count in the
theorem is the `calls` field of the executable result. This is a
comparison bound. Traversals, label operations, cache lookups and
comparisons of local positions are uncharged. There is no verified
machine-time bound.

[check_direct.py](check_direct.py) runs Lean and compares the returned
sets with both Python's recursive implementation and its reference
evaluator, including ties, branching and path compression. The Lean
proof compares the executable with the [sorted-batch semantics](LinearMatroid/TwoCompileHeap.lean).
Agreement with the Python source is tested separately.
