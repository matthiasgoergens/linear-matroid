# Shy heaps, observable soft heaps and matroid certificates

## From operations to bases

Insert distinct labelled occurrences and occasionally remove any current
occurrence. Ignore unsuccessful deletes, identifiable by counts alone.
After n insertions let d_i count removals through the end of the block
following insertion i. Write h_i = i − d_i, including the final block.
The possible final survivor sets are exactly

    |B| = h_n,       |B ∩ [1,i]| ≤ h_i  for every i.

Necessity follows from the live set size. For sufficiency, protect the
members of B and remove only other items. By each block end there have
been at least d_i unprotected arrivals. Subsets satisfying the inequalities
are the independent sets of a chain of capacities. For augmentation from
I towards a larger feasible J, take the largest prefix tight for I (allow
the empty prefix). Some element of J − I lies beyond it and can be added.
Feasible full sets exist by execution. This is the nested or Schubert
matroid convention used here, sometimes called a freedom matroid.
The inequalities fix the meaning independently of naming conventions.
For terminology see [Lattice Path Matroids and Quotients](https://link.springer.com/article/10.1007/s00493-024-00085-4).

Deleting the minimum each time maximises the survivors. For each threshold,
count the items strictly above it. Insertions update this count exactly,
and a delete-min replaces the count c by min(c,new size), the largest
possible value. Induction gives simultaneous threshold optimality and
hence the greedy basis. Reversing the order gives minimum survivors.

* **Direct scheduling.** Give job i deadline min_{j≥i} h_j. These deadlines
  are nondecreasing. Earliest-deadline feasibility gives the same prefix
  constraints (deadline zero means a loop). Conversely, with jobs ordered
  by deadline, use the running capacity min(i,deadline_i) after insertion i
  whenever reachable, replacing it by min(previous capacity + 1,deadline_i)
  starting from zero. This enforces exactly the feasible prefixes, since
  the previous bound can increase by at most one new job.
* **Dual scheduling.** Number removal slots backwards. Each inserted item
  has deadline equal to the number of removals after its insertion.
  Assigning items to those slots identifies the deleted-set bases,
  complementary to survivors. Equivalently, complementing the prefix
  constraints gives lower bounds d_i, or upper bounds d_n − d_i on
  reversed prefixes of length n−i. Normalise unreachable capacity jumps
  as above. Reversing raw commands literally need not yield a legal trace.
* **Balanced parentheses.** For the maximum-weight balanced subsequence,
  let B consist of selected opens and *unselected* closes. Balance means
  |B| equals the total number of closes and every prefix contains at least
  as many B elements as original closes. These are reversed chain bounds.
  Give opens their weight and closes its negation. Add back the constant
  sum of all close weights to recover the objective. This covers the
  empty subsequence and arbitrary signs.

With n = 2R two disjoint survivor bases exist exactly when h_i ≥ ⌈i/2⌉
for all i. Necessity follows by summing the two counts and sufficiency by
taking odd and even positions. All removals at the end give a uniform
matroid.

## Provenance

* [Karger, thesis §11.2.3](https://people.csail.mit.edu/karger/Papers/thesis.pdf#page=201)
  treats unit-time scheduling. His sampling bound there is still
  O(n log n) at half rank.
* Matthias Görgens asked the [scheduling question](https://cs.stackexchange.com/q/56643/50292)
  in 2016 and [posted his solution](https://cs.stackexchange.com/a/171695/50292)
  on 9 April 2025. He calls the offline problem a shy heap. His algorithm
  combines opposite passes with soft heaps and reduces to a smaller minor.
* [Berendsohn, Gorbachev and Kozma, The Sync Heap, v2](https://arxiv.org/pdf/2608.07134v2)
  acknowledge the independent solution just before §2. Their Heap Evaluation
  algorithm chooses a direction according to the number of successful
  deletions. At error 1/4 at least n/4 items are settled per round.
  The broader sync heap allows intermediate inspections.
* The separate [2019 approximate heaps paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.95/LIPIcs.ICALP.2019.95.pdf)
  and [KKZZ on selection](https://arxiv.org/abs/1802.07041) are distinct
  references. See [PRIOR.md](../structure/PRIOR.md) for the existing Lean development.

## Görgens's set-valued interface

At **every prefix** of a legal trace let E be the occurrences inserted so
far, N = |E|, H the hard delete-min results and R the union of soft output
batches. An insert is silent. Each successful extract returns a possibly
empty batch of previously inserted occurrences. Require

    H ⊆ R,                 |R − H| ≤ εN.

Prefer disjoint batches. Otherwise count only first reports and account
separately for deduplication. Equivalently E − R is a certified subset
of the hard survivors missing at most εN of them. A report is irrevocable.
We never have to distinguish an actual pop from an early disclosure.

For unique batches the outstanding excess b = |R| − |H| changes by k−1
when an extraction reports k items. Insertions increase the permitted
budget without changing b. An empty batch spends one outstanding early
report. This arithmetic is necessary but cannot tell us *which* items
are safe to skip. The first extraction must include the actual minimum.

### Why a conventional heap implements it

Assume only extractions admit corruptions, effective keys only increase,
and an extraction takes a minimum effective key before admitting new
corruptions. Use the usual distinct order on original items. Report each
item on first corruption or actual extraction, whichever happens first.

To prove inclusion, fix a threshold a and count currently resident keys
strictly below a. For effective keys this count is at most the hard count.
Inserting updates both equally, extracting maps both counts through
c ↦ max(0,c−1), and corruption can only decrease the soft count.
If an unreported resident x had been deleted by the hard heap, consider
the first such hard deletion of x. Just after it, the hard count of keys
**at most** x is zero, whereas the soft count would include x. The same
threshold argument works with ≤. Thus H ⊆ R at every prefix.

Let X be the actual soft pops and C the currently resident admitted items.
Then R is the disjoint union of X and C, and |X| = |H|, so

    |R − H| = |C|.

The bound is on **simultaneous** resident corruptions. The cumulative
number ever corrupted can be much larger. The cardinality implication
is [formalised here](../../LinearMatroid/Reduction.lean) under the stated set
hypotheses. An implementation corrupting on insert needs a separate
argument. The convention above avoids this issue.

### Counters and witnesses

In a node with one unreported representative and an admitted list sharing
its effective key, break ties by consuming admitted items first. For this
interface they can be replaced by a count. The representative still
supplies the effective key and any pending witness information.

    extract_min():
        v = minimum_node()
        if v.count > 0:
            v.count -= 1
            return {}
        return extract_representative_and_refill(v)

No new reports are needed on the counter branch. The other branch reports
at least the representative and possibly newly admitted items. Move counts
with their groups when merging. This is a simplification for such an
implementation, not a normal-form theorem about every possible batch API.
Addressable deletion or a client asking for actual popped identities can
invalidate it. Pending items still need identities and witnesses. Exposing
them as soon as some internal ordering information is lost could blow
the budget. See [Brodal, Soft Sequence Heaps](https://arxiv.org/abs/2008.05398).

## Applications of the same inclusion

**Two passes.** An ordinary pass certifies all unreported survivors, at
least n−d−εn for d removals. The complementary reversed pass certifies
at least d−εn deleted items. These are disjoint. Contract certified
survivors, delete certified nonmembers, and solve the remaining minor on
at most 2εn elements. For constant ε < 1/2 and linear work per round
this is linear. The restricted family must support the reduced problem
or an equivalent encoding. See [PRIOR.md](../structure/PRIOR.md) for the trace proof.

**Selection from a heap-ordered binary tree.** This is a uniform-matroid
optimum with extra order information and a target cost O(k), even if the
tree is much larger. Start by inserting the root. For k−1 extractions
insert every child of every first-reported node. Select the k smallest
among *all* inserted nodes using linear selection. For 1 ≤ k ≤ tree size,
the hard heap on the same adaptively generated insertion trace extracts
the true global minima in order. Inductively the next minimum has either
no parent or a previously hard-extracted parent, hence has been inserted.
An early report can reveal children too soon but cannot remove their
parent from the reference hard heap. At the end the kth node is present.
With N insertions, N ≤ 1 + 2(k−1+εN), giving N = O(k) for ε < 1/2.
This is the set-valued view of [KKZZ §3](https://arxiv.org/pdf/1802.07041).

**Static weight perturbations.** If only items C have their weights raised,
every unaltered member of the original minimum basis B remains in the new
optimum B′, by diminishing returns. Thus B ⊆ B′ ∪ C. This is useful for
static perturbations. Replacing C by *currently* corrupted items after
a dynamic run is unjustified without an invariant like the prefix proof.

**MST and many heaps.** [Chazelle, pp. 1033–34, Lemmas 4.1–2](https://www.cs.princeton.edu/courses/archive/fall03/cs528/handouts/Minimum%20Spanning%20Tree-Inverse.pdf)
uses heaps indexed by nodes and pairs along an active path. Separate heaps
help control repeated corruption as bad edges leave. During a hierarchy
construction, at most 4m₀ insertions occur and the bad edge count is at
most m₀/2 + d³n₀ in his notation. This is motivation for tracking total
participation. Chazelle also uses access to specific edges and working
costs. We have no proof that the weaker interface alone suffices there.

## Elementary offline solution and remaining directions

**Offline goal resolved in this repository.** [Block compression](../../shy/README.md)
gives a deterministic linear algorithm without a soft heap. It replaces
each block with two sorted groups, rounds their threshold counts in
opposite directions, solves the compressed trace and lifts certified items.
The question of simplifying the online heap remains separate.

### Original experiments

1. **Offline only.** Return two disjoint sets of definite decisions and
   unresolved items of expected size at most αn, α < 1. This allows
   nonmonotone internal guesses. A weight pivot and a counter tell which
   deletions consume cheap elements. Recursing on both sides each time
   can cost n log n. Find a way to settle enough identities cheaply.
2. **Streaming.** Keep the prefix inclusion unconditional. An expected
   excess bound suffices for some offline clients, but a fixed-trace
   expectation alone need not survive adaptive generation or stopping.
   Try to simplify the witness mechanism as well as the admitted lists.
3. **Lazy merge experiments.** Brodal §4 uses higher arity and double
   refills. In a four-way version, a height h node can combine two
   child packets per refill above threshold H. Its packet size is at
   most 2^{max(0,h−H)}. With at most N/4^h nodes per height the sum of
   capacities above H is O(N/4^H). For a binary thought experiment mark
   each eligible level independently with probability 1/2 and pair only
   on marked levels. After h levels the number X of marks is binomial,
   so E[2^X] = (3/2)^h and E[2^{-X}] = (3/4)^h. These are size estimates,
   not a working randomised heap. A proof must account for partial
   packets, live witnesses, refill cost, joins and adaptive use.
4. **Beyond chains.** For a general matroid try multiple presentations,
   adaptive restrictions and certified minors. A static one-sided solver
   suffices for optimisation by duality. It need not also implement the
   online batch interface. [Small restrictions alone have a limitation](../lower-bounds/COVERS.md).

[One-sided progress on two bases](../projections/PARTIAL_STEP.md) turns the report
excess into a residual rank and isolates a sufficient general primitive.
