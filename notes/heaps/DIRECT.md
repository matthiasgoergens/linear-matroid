# Executable elementary two-ended solver

[DirectDemo.lean](../../DirectDemo.lean) calls the recursive Lean port of
[Solver.solve](../../scripts/two_sided.py). It needs only the operation tree and a
Boolean comparison oracle on labels. It uses neither soft heaps nor
exhaustive search.

```sh
lake build
lake env lean -s 65536 DirectDemo.lean
python3 -B scripts/check_direct.py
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

The demo also melds two 1,024-label subtrees, inserts another 24 labels
and empties the result. It accepts 1,012 labels in 20,349 queries. This
now fits in the base case. The 8,728-label example exercises recursion
and a fork with two large children. It takes 144,547 queries. These counts
are specific to the examples.

## Interfaces and proofs

The following functions live in `LinearMatroid.Two.Direct`. Distinct
occurrences need distinct labels. A comparator answers whether the
first priority is at most the second. Ties go in increasing label order.

| Function | Input and output | Checked theorem | Query bound |
|---|---|---|---|
| [basis](../../LinearMatroid/TwoBasis.lean) | Upper quotas to optimal basis mask, rank inferred | `basis_polynomial` | 35n |
| [solve](../../LinearMatroid/TwoExecute.lean) | Closed heap to accepted labels | `solve_correct` | 35n |
| [classify](../../LinearMatroid/TwoExecute.lean) | Arbitrary heap to rejected, live and accepted labels | `classify_correct`, `oracle_correct` | 70n |
| [quotas](../../LinearMatroid/TwoQuotaRun.lean) | Quota tree and feasible size to optimal labels | `quotas_correct` | 35n |
| [maximum](../../LinearMatroid/TwoQuotaRun.lean) | Viable tree to an optimal largest feasible set | `maximum_correct` | 35n |
| [flat](../../LinearMatroid/TwoFlatRun.lean) | Laminar interval rules and feasible size to optimal labels | `flat_oracle`, `flat_signed` | 35n |

Use `largest xs rules` for a feasible flat instance of unknown rank.
The functions assume the stated preconditions. For example `solve`
expects an empty final heap. Use `classify` when live elements may remain.
`flat` assumes a feasible size and does not report invalid inputs.
For upper quotas alone set every lower bound to zero.
[buildTree](../../LinearMatroid/TwoCompileFamily.lean) chooses the largest proper
rule containing the first label, with a singleton fallback, and recurses
on the two parts. This step makes no priority queries.

## Port and proof structure

* [TwoOrder](../../LinearMatroid/TwoOrder.lean) merge-sorts each local block.
  Each merge step with two nonempty lists asks one question and adds one
  to the count. [TwoCache](../../LinearMatroid/TwoCache.lean) indexes the sorted
  labels. The remaining local comparisons inspect cached positions.
  The Python prototype caches individual comparisons on demand instead.
* [TwoWalk](../../LinearMatroid/TwoWalk.lean) expands the input into binary joins
  and buffers paths with small side trees. The buffer proof bounds both
  local queries and emitted batches. Lean uses block size 4,096, so each local
  sort sees at most 8,192 labels. Python defaults to 1,408.
* [TwoPack](../../LinearMatroid/TwoPack.lean) computes the same six classes as
  Python's `pack_path` by evaluating changes in threshold counts at both
  extreme incoming orders. Python explicitly simulates the extremes.
  A terminal with no incoming heap is evaluated directly.
* [TwoEightPick](../../LinearMatroid/TwoEightPick.lean) takes sorted positions 1, 9, 17 and
  so on. Rejection of a representative certifies it and up to seven
  preceding neighbours. Python retains groups of four. [TwoDelete](../../LinearMatroid/TwoDelete.lean) removes
  the marks from the original tree and cancels minimum pops on their
  paths. Python recomputes residual quotas.
* [TwoDirect](../../LinearMatroid/TwoDirect.lean) runs both recursive calls.
  Internally it records rejections, then complements the mask to return
  the accepted labels. When fewer than half are rejected it dualises
  the tree and reverses the entire comparison, including ties.
  The fuel parameter starts at n. The proof shows each recursive input
  is strictly smaller, so no nonempty input exhausts fuel.

## Why 35n comparisons suffice

Let c be the comparisons used by batching, h the number of batches
it produces, s the sample size and r the number of residual labels.
[TwoEightPick](../../LinearMatroid/TwoEightPick.lean) proves

    8(s + r) ≤ 5n + 119h.

Here is where 119 comes from. Write d for the number of minimum pops
after orienting the heap, q for the number in the sample and z for
the number of original labels marked for removal. We have

    8s ≤ n + 7h,    d ≤ 8q + 7h,    8q ≤ z + 7h.

Thus z ≥ d − 14h ≥ n/2 − 14h. Substituting r = n − z gives the
claimed 7 + 8·14 = 119. The earlier groups of four gave
4(s + r) ≤ 3n + 27h. Moving to eight reduces the leading recursive
fraction from 3/4 to 5/8 at the expense of larger rounding losses.

For induction we need c + 35(s+r) ≤ 35n. Multiplying through by
eight shows that 8c + 4,165h ≤ 105n suffices.
[TwoWalk](../../LinearMatroid/TwoWalk.lean) proves a stronger invariant
for a partially compressed subtree with m pending labels

    8c + 4,165h + 105m + 49,996 ≤ 105n.

* A terminal of size t between 4,097 and 8,192 emits three batches.
  Balanced merge sort costs at most 13t − 8,191 comparisons by
  `local_order_affine`. Thus 8(13t − 8,191) + 3·4,165 + 49,996 ≤ 105t.
* Closing a pending path emits at most six batches. Sorting m labels
  costs at most 12m + 1 by `local_order_tight`. Thus closing costs
  at most 96m + 24,998 in the scaled inequality. For m > 4,096 the
  105m term covers this. For shorter paths use up to 24,998 from the
  reserve. At a fork the two children each retain at least 24,998,
  restoring the full reserve at the parent.

At the root this gives 8c + 4,165h + 24,998 ≤ 105n. The positive slack
forces both calls to be strictly smaller. Inputs of size at most 4,096
use a direct sort with at most 12n comparisons.

The query count is the `calls` field of the executable result.
The following work analysis accounts separately for structural operations.

[scripts/check_direct.py](../../scripts/check_direct.py) runs Lean and compares the returned
sets with both Python's recursive implementation and its reference
evaluator, including ties, branching and path compression. The Lean
proof compares the executable with the [sorted-batch semantics](../../LinearMatroid/TwoCompileHeap.lean).
Agreement with the Python source is tested separately.

## Structural work

The [RAM version](RAM.md) goes further than the structural model below.
It expands fixed-block operations into metered list and tree procedures
and includes a separate evaluator for compatible DAG quotas.
The [linear version](../../LinearMatroid/LinearRun.lean) prunes the compressed
tree in the second recursive call. This can change the comparison trace.
The correctness theorem compares the result to the heap specification.

For the upper-quota problem use [basis](../../LinearMatroid/TwoBasis.lean).
It takes a list of labels, a list of `Family.Rule` and a Boolean comparator.
Apply the returned mask to the input list. For example, in
[DirectDemo.lean](../../DirectDemo.lean) the rank is two and at most one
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
| Closed heap | 35n | P(M) |
| Three final sets | 70n | 2M + 4P(M+1) |
| Quota tree with t nodes | 35n | (t+1)² + P(3(t+1)) |
| Flat intervals, feasible size | 35n | F(n,r) |
| Upper quotas, rank inferred | 35n | r + 2F(n,r) + n(n+1) |

[TwoPolynomial](../../LinearMatroid/TwoPolynomial.lean) proves
P(M) ≤ 37,000(M+1)⁴ and F(n,r) ≤ 90,000,000((n+1)(r+1))⁴
in `quartic` and `flat_degree`. The last row includes one decoding
of the mask on every input label.

### What is counted

The work functions define an upper cost semantics for the direct code.
A traversal charges for visited constructors and list cells. Arithmetic on
counts, label tests, the supplied rule membership predicates and priority
queries are unit operations. Local bag operations such as sorting and
indexing up to 8,192 labels are fixed-size primitives. Their priority
queries still count individually toward the separate comparison bound.

* [TwoFamilyWork](../../LinearMatroid/TwoFamilyWork.lean) charges for the splits,
  nested membership scans, wrappers and recomputation of quota endpoints.
  The compiled heap has mass at most 3(2 + 2n(r+1)).
* [TwoWalkWork](../../LinearMatroid/TwoWalkWork.lean) follows the batching branches.
  It checks the local size limit, counts even empty path steps, and charges
  for repeated copying and threshold scans. `batchWork_spec` gives a cubic
  bound per batching call.
* [TwoShape](../../LinearMatroid/TwoShape.lean) proves that the entire sample
  has mass at most n. In particular, counting only nonempty batches would
  miss a potential source of growth. Pruning can only decrease mass.
* [TwoMeter](../../LinearMatroid/TwoMeter.lean) instruments the two recursive
  calls. A returned mask carries a charge per future probe. Selecting
  marked labels pays for the sample probes, pruning scans each arrival
  twice, and decoding pays for residual mask lookups. `Meter.execute_eq`
  proves erasing this instrumentation gives the same answer and query
  count as `solve`.
* [TwoBudget](../../LinearMatroid/TwoBudget.lean) uses the fact that sample
  and residual label counts sum to strictly less than the parent's.
  Thus 2n+1 pays for every invocation including empty leaves. Each
  invocation fits the same structural size bound, giving the fourth power.

The charges are specified by hand. Lean verifies their bounds and the
erasure theorem. Relating each charge to a constant amount of machine
work is a modelling assumption. There is no verified instruction count,
bit complexity or bound on arbitrary user-supplied predicate code.
Run the direct functions for actual computation. Evaluating a work
expression separately can replay parts of the algorithm.
