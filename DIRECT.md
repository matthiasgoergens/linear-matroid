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
It accepts 1,012 labels in 31,891 queries, down from 820,831 with insertion
sort and the previous block size. The 4,376-label example exercises a
fork with two large children and takes 71,710 queries. These counts are
specific to the examples.

## Interfaces and proofs

The following functions live in `LinearMatroid.Two.Direct`. Distinct
occurrences need distinct labels. A comparator answers whether the
first priority is at most the second. Ties go in increasing label order.

| Function | Input and output | Checked theorem | Query bound |
|---|---|---|---|
| [basis](LinearMatroid/TwoBasis.lean) | Upper quotas to optimal basis mask, rank inferred | `basis_polynomial` | 50n |
| [solve](LinearMatroid/TwoExecute.lean) | Closed heap to accepted labels | `solve_correct` | 50n |
| [classify](LinearMatroid/TwoExecute.lean) | Arbitrary heap to rejected, live and accepted labels | `classify_correct`, `oracle_correct` | 100n |
| [quotas](LinearMatroid/TwoQuotaRun.lean) | Quota tree and feasible size to optimal labels | `quotas_correct` | 50n |
| [maximum](LinearMatroid/TwoQuotaRun.lean) | Viable tree to an optimal largest feasible set | `maximum_correct` | 50n |
| [flat](LinearMatroid/TwoFlatRun.lean) | Laminar interval rules and feasible size to optimal labels | `flat_oracle`, `flat_signed` | 50n |

Use `largest xs rules` for a feasible flat instance of unknown rank.
The functions assume the stated preconditions. For example `solve`
expects an empty final heap. Use `classify` when live elements may remain.
`flat` assumes a feasible size and does not report invalid inputs.
For upper quotas alone set every lower bound to zero.
[buildTree](LinearMatroid/TwoCompileFamily.lean) chooses the largest proper
rule containing the first label, with a singleton fallback, and recurses
on the two parts. This step makes no priority queries.

## Port and proof structure

* [TwoOrder](LinearMatroid/TwoOrder.lean) merge-sorts each local block.
  Each merge step with two nonempty lists asks one question and adds one
  to the count. [TwoCache](LinearMatroid/TwoCache.lean) indexes the sorted
  labels. The remaining local comparisons inspect cached positions.
  The Python prototype caches individual comparisons on demand instead.
* [TwoWalk](LinearMatroid/TwoWalk.lean) expands the input into binary joins
  and buffers paths with small side trees. The buffer proof bounds both
  local queries and emitted batches. Lean uses block size 2,048, so each local
  sort sees at most 4,096 labels. Python defaults to 1,408.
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

## Why 50n comparisons suffice

Let c be the comparisons used by batching, h the batches it produces,
s the sample size and r the number of residual labels. The
[sample proof](LinearMatroid/TwoSample.lean) keeps its rounding term
instead of immediately bounding the two calls by a fixed fraction.

    4(s + r) ≤ 3n + 27h.

To prove a total of 50n by induction, we need to pay c plus 50(s+r).
Multiplying by four shows that it suffices to prove
4c + 1,350h ≤ 50n. This lets a pass with many batches benefit from
the lower cost of sorting smaller blocks.

[TwoWalk](LinearMatroid/TwoWalk.lean) proves the stronger invariant
for a partially compressed subtree with m pending labels

    4c + 1,350h + 50m + 16,208 ≤ 50n.

* A terminal of size t between 2,049 and 4,096 emits three batches.
  Balanced merge sort costs at most 12t − 4,095 comparisons by
  `local_order_affine`. So 4(12t − 4,095) + 3·1,350 + 16,208 ≤ 50t.
* Closing a pending path emits at most six batches. Sorting m labels
  costs at most 11m + 1 by `local_order_tight`. Thus closing costs at
  most 44m + 8,104 in the scaled inequality. For m > 2,048 the 50m
  term alone covers this. For shorter paths use up to 8,104 from
  the reserve. At a fork the two children each retain at least 8,104,
  restoring the full reserve at the parent.

At the root this gives 4c + 1,350h + 8,104 ≤ 50n. The positive slack
forces both calls to be strictly smaller. Inputs of size at most 2,048
use a direct sort with at most 11n comparisons.

The query count is the `calls` field of the executable result.
The following work analysis accounts separately for structural operations.

[check_direct.py](check_direct.py) runs Lean and compares the returned
sets with both Python's recursive implementation and its reference
evaluator, including ties, branching and path compression. The Lean
proof compares the executable with the [sorted-batch semantics](LinearMatroid/TwoCompileHeap.lean).
Agreement with the Python source is tested separately.

## Structural work

For the upper-quota problem use [basis](LinearMatroid/TwoBasis.lean).
It takes a list of labels, a list of `Family.Rule` and a Boolean comparator.
Apply the returned mask to the input list. For example, in
[DirectDemo.lean](DirectDemo.lean) the rank is two and at most one
element can come from the first pair. The call returns labels 0 and 2
in five comparisons.

`basis_polynomial` assumes distinct labels, laminar supports and a weak
order. It proves `Comparison.Optimal`, including dominance over *smaller*
feasible sets. To see why the fixed-size algorithm suffices, take any
witness from the older `Comparison.upper` theorem. Its cardinality must
equal the rank computed by `largest`. The direct solution therefore
dominates that witness, which in turn dominates every feasible set.
Only the proof uses this witness. The executable sets lower quotas to
zero, computes the rank, solves the fixed-size instance and returns a mask.

### Bounds

Write n for the number of labels, r for the number of rules and M for
the number of heap tree constructors plus label occurrences. Empty
operations contribute to M. The following bounds are deliberately loose.
The constants measure the chosen structural charges.

| Interface | Queries | Structural work upper bound |
|---|---:|---:|
| Closed heap | 50n | P(M) |
| Three final sets | 100n | 2M + 4P(M+1) |
| Quota tree with t nodes | 50n | (t+1)² + P(3(t+1)) |
| Flat intervals, feasible size | 50n | F(n,r) |
| Upper quotas, rank inferred | 50n | r + 2F(n,r) + n(n+1) |

[TwoPolynomial](LinearMatroid/TwoPolynomial.lean) proves
P(M) ≤ 37,000(M+1)⁴ and F(n,r) ≤ 90,000,000((n+1)(r+1))⁴
in `quartic` and `flat_degree`. The last row includes one decoding
of the mask on every input label.

### What is counted

The work functions define an upper cost semantics for the direct code.
A traversal charges for visited constructors and list cells. Arithmetic on
counts, label tests, the supplied rule membership predicates and priority
queries are unit operations. Local bag operations such as sorting and
indexing up to 4,096 labels are fixed-size primitives. Their priority
queries still count individually toward the separate comparison bound.

* [TwoFamilyWork](LinearMatroid/TwoFamilyWork.lean) charges for the splits,
  nested membership scans, wrappers and recomputation of quota endpoints.
  The compiled heap has mass at most 3(2 + 2n(r+1)).
* [TwoWalkWork](LinearMatroid/TwoWalkWork.lean) follows the batching branches.
  It checks the local size limit, counts even empty path steps, and charges
  for repeated copying and threshold scans. `batchWork_spec` gives a cubic
  bound per batching call.
* [TwoShape](LinearMatroid/TwoShape.lean) proves that the entire sample
  has mass at most n. In particular, counting only nonempty batches would
  miss a potential source of growth. Pruning can only decrease mass.
* [TwoMeter](LinearMatroid/TwoMeter.lean) instruments the two recursive
  calls. A returned mask carries a charge per future probe. Selecting
  marked labels pays for the sample probes, pruning scans each arrival
  twice, and decoding pays for residual mask lookups. `Meter.execute_eq`
  proves erasing this instrumentation gives the same answer and query
  count as `solve`.
* [TwoBudget](LinearMatroid/TwoBudget.lean) uses the fact that sample
  and residual label counts sum to strictly less than the parent's.
  Thus 2n+1 pays for every invocation including empty leaves. Each
  invocation fits the same structural size bound, giving the fourth power.

The charges are specified by hand. Lean verifies their bounds and the
erasure theorem. Relating each charge to a constant amount of machine
work is a modelling assumption. There is no verified instruction count,
bit complexity or bound on arbitrary user-supplied predicate code.
Run the direct functions for actual computation. Evaluating a work
expression separately can replay parts of the algorithm.
