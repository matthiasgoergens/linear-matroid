# Charging for the work between comparisons

The [Fast solver](../../LinearMatroid/LinearRun.lean) takes **linear charged
work** on heap and quota trees. It uses a Boolean comparison oracle.
Lean proves both the output specification and the work bound for the
executable recursion. The [model](#cost-model-and-proof-boundary) uses
hand-priced blocks and direct addressing. The constants are loose.

```sh
lake build
lake env lean -s 65536 LinearDemo.lean
lake env lean -s 65536 RamDemo.lean
lake env lean Audit.lean
lake env leanchecker LinearMatroid
```

For an example using the older flat-rule interface, this selects a basis of a laminar matroid with a global
capacity of two and at most one label from {2,3}.

```lean
import LinearMatroid.RamFlat
open LinearMatroid

def rules : List Family.Rule :=
  [⟨fun x => decide (x ≥ 2),1⟩,⟨fun _ => true,2⟩]
def result := Ram.basis [0,1,2,3] rules (fun i j => decide (i ≤ j))
#eval (result.val.val, result.val.calls, result.steps)
-- ([1, 3], 4, 2746061236)
```

The last number is a padded charge. It is unsuitable for benchmarking.
For example, cached sorting reserves enough time for two worst-case
local index scans on every sorting step, even when that step only reads
a list cell. [RamDemo](../../RamDemo.lean) also exercises a recursive call on
4,097 tied labels and compares the returned labels and query count with
the direct solver.

## End-to-end bounds

Let n be the number of distinct input labels, M the number of heap
constructors plus label occurrences, t the number of quota-tree nodes,
and r the number of flat rules. Write D = (n+1)(r+1). Empty heap
operations count towards M. For a DAG, the input is already a list of
quota supports, with a membership test for each. Computing reachability
from an edge list is outside the interface.

| Interface and theorem | Weight queries | Maximum charge |
|---|---:|---:|
| [Fast.solve_correct](../../LinearMatroid/LinearRun.lean), closed heap | 35n | 10⁴⁰M |
| [Fast.classify_correct](../../LinearMatroid/LinearRun.lean), all three sets | 70n | 10⁴⁰M |
| [Fast.quotas_correct](../../LinearMatroid/LinearRun.lean), prescribed size | 35n | 10⁴¹(t+1) |
| [Fast.maximum_correct](../../LinearMatroid/LinearRun.lean), maximum feasible size | 35n | 2·10⁴¹(t+1) |
| [Closed heap, solve_correct](../../LinearMatroid/RamSolve.lean) | 35n | 10⁴²(M+1)⁴ |
| [Three final sets, classify_correct](../../LinearMatroid/RamClassify.lean) | 70n | 10⁴²(M+2)⁴ |
| [Quota tree, quotas_correct](../../LinearMatroid/RamFlat.lean) | 35n | 10⁴⁵(t+1)⁴ |
| [Flat intervals, flat_correct](../../LinearMatroid/RamFlat.lean) | 35n | 10⁴⁸D⁴ |
| [Largest feasible flat team, maximum_correct](../../LinearMatroid/RamFlat.lean) | 35n | 10⁴⁹D⁴ |
| [Upper-quota basis, basis_correct](../../LinearMatroid/RamFlat.lean) | 35n | 10⁵⁰D⁴ |
| [Compatible splits, dag_correct](../../LinearMatroid/RamCompatible.lean) | 35n | 10⁵⁰D⁴ |
| [Largest feasible team under compatible splits, dagMaximum_correct](../../LinearMatroid/RamCompatible.lean) | 35n | 10⁵¹(n+1)D⁴ |

The same preconditions as for the direct algorithm apply. The comparator
is a weak order. The rules must be laminar or, for the last two rows,
[compatible](DAG.md). A prescribed size must be feasible. A maximum-size
interval problem must have at least one feasible size. These are promises
on inputs. The step bounds do not include validating the promises.

## Why the tree recursion is linear

Consider a tree with thousands of empty operations below a large batch.
Pruning labels can leave that whole path intact. A proof that only counts
surviving labels gives no geometric series for the cost of visiting it.

1. [Annotate](../../LinearMatroid/LinearIndex.lean) subtrees with label and live
   counts. The [walk](../../LinearMatroid/LinearWalk.lean) can then choose a branch
   without scanning it again. A pending path carries credit proportional
   to its span, including empty steps. [Flushing](../../LinearMatroid/LinearBuffer.lean)
   spends that credit. Local sorting and lookups involve at most 8192 labels.
2. Form a compressed tree P. Batching permutes the labels and preserves
   the evaluation at every weight threshold. Therefore each label has
   the same minimum-pop status in P as in the original tree. Solve the
   sample, mark certified minimum pops, then **prune P itself**. Restoration
   on P answers the original question, even if its internal history differs.
3. Let A be the sample and B the pruned tree. Write h for the number
   of batches in P. The label bound is 8(nA+nB) ≤ 5n+119h.
   The extra constructors cost at most 6h in A and 3h in B.
   With 4096h ≤ 15n, [children_contract](../../LinearMatroid/LinearShrink.lean)
   gives 7(MA+MB) ≤ 5n ≤ 5M. Thus even the sum of masses over the
   entire recursion is at most 7M/2.
4. [Materialise](../../LinearMatroid/LinearSolve.lean) each returning mask
   in one pass. A parent can now test a label without walking down a
   chain of closures. One direction bit handles any number of reversals.
   The quota compiler computes both endpoints with each subtree. Its
   output has mass at most three times the number of nodes it compiles.

The first four rows use this algorithm. The remaining rows retain the
earlier implementation. In particular a list of membership predicates
requires separate work to discover the hierarchy.

## Cost model and proof boundary

[Run](../../LinearMatroid/RamBasic.lean) is a pair of a value and a natural
number. Like a writer monad, it allows a caller to use the result of a
subcall more than once and pay once. The code uses explicit let bindings
and sums. The earlier implementation gives each mask probe its own Run.
Fast charges for probes in the caller, using one indexed read per
materialised mask.

[makeTable_machine](../../LinearMatroid/LinearTable.lean) verifies a sequence
of memory transitions for building and querying a table. Reserve a fresh
zeroed address interval of stride U larger than every label for each
table. Advance the base by U in one word operation. Only touched words
cost time. The word width must cover all these intervals. This uses
potentially much more address space than the number of words touched.
Lean simulates the contents with a TreeSet, whose execution time differs
from the machine charge. The separate dense scratch-array lemma is
independent of the recursive proof.

The intended machine uses persistent linked cells and a stack. A
pointer, label, count or address fits a word. Field reads and writes,
word arithmetic, branches, and transfers of control have constant cost.
Use bump allocation and keep cells until the computation ends. Input
priority queries and input membership tests each take one unit. For
instance a membership predicate may read an indexed bit table. The
word size must accommodate intermediate counts and the addresses of
allocated cells. The instrumentation counters are mathematical naturals
and can be erased.

The formal cost semantics uses **hand-priced straight-line blocks**.
For example a nonempty append frame adds 20 units, and a merge frame
with two nonempty lists adds 48 plus one comparator call. The intended
allowances include saving live pointers, returning and allocating output
cells. Lean checks the recursive sums, lookup allowances, size bounds,
answer equivalences and polynomial inequalities. The correspondence
between each fixed block and its assigned RAM instruction allowance
is a modelling assumption. A Run can in principle package an arbitrary
Lean expression at zero cost. There is no formal compiler to an instruction
set enforcing the prices, no proof of absence of finite-word overflow,
and no bound on Lean runtime, garbage collection or arbitrary callback
implementations. The RAM interpretation depends on this boundary.

## How the earlier polynomial charges compose

* [Sorting](../../LinearMatroid/RamOrder.lean) pays for splitting lists,
  comparisons and merge allocations. [Local lookup](../../LinearMatroid/RamLists.lean)
  uses a linear scan of sorted labels. `keys_eq` connects the scan to
  cached positions. `key_steps` bounds every scan, and `sort_factor`
  proves that for at most 8,192 labels the million-unit lookup
  allowance always suffices. The implementation needs no hashing assumption.
* [Bag evaluation](../../LinearMatroid/RamBags.lean) charges for stable sorting,
  cutting and joining lists. [Tree operations](../../LinearMatroid/RamTree.lean)
  include repeated size scans, dualisation, binary expansion and pruning.
* [Detachment](../../LinearMatroid/RamSides.lean), [threshold sweeps](../../LinearMatroid/RamPaint.lean),
  [colour buckets](../../LinearMatroid/RamBuckets.lean) and [rebuilding](../../LinearMatroid/RamPack.lean)
  account for unbounded path lengths, including steps with no labels.
  [batch_steps](../../LinearMatroid/RamWalk.lean) charges the full batching walk
  at most 10³⁵(M+1)³ units. Each visited node can spend a quadratic
  allowance on traversals and copying.
* [Sampling](../../LinearMatroid/RamSample.lean) computes the two sizes as it
  builds the sample. Each marking probe calls a metered mask. The
  [recursive proof](../../LinearMatroid/RamSolve.lean) bounds the cost of
  invoking a mask on **any** label by 100(k+1)(M+1) for a subproblem
  of k labels. The mask follows only the residual chain. The sample
  answer has already been used to materialise the marked list.
  Every reversed comparator costs an extra forwarding step, covered
  by an allowance proportional to the initial fuel per query.
* Both children fit within the original mass bound. Their label counts
  sum to less than the parent's count. Thus at most 2n+1 calls each
  spend a cubic allowance, giving a fourth power. The final filter
  and the separate decoding of the three heap outputs are included.
* [Quota assembly](../../LinearMatroid/RamQuota.lean) includes the nested
  membership scans, equality searches and endpoint computations.
  The compiled heap mass is at most 3(2+2n(r+1)).
  [DAG rank search](../../LinearMatroid/RamDag.lean) adds at most n candidate
  tests, including rebuilding the hierarchy at each size. Complemented
  predicates receive an extra factor of 20.
