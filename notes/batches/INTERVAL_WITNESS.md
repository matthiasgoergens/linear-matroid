# Two keys suffice to witness an unresolved submodular request

[Hidden cuts](ADAPTIVE_CUT.md) use the witness with dynamically changing boundaries.

Consider [adaptive greedy requests](ADAPTIVE_SHUFFLE.md) on the same
n keys. The client sees only final answers. The solver knows a chain
of point keys. Each remaining key is in a known open interval between
chain entries or sentinels. Ignore any other constraints. A request
asks for greedy increments of a normalised submodular function f,
including minimum basis as a special case.

**Witness.** Either the answer is known or we can name two keys x,y.
Fix every other key to **any** consistent positions. Varying just
x,y within their intervals can still change the answer. A named
point must stay fixed. The pair depends on the intervals and request
alone. All choices can be made without comparisons of unknown keys.

One key need not suffice. For minimum on intervals (0,2) and (1,3),
the real values might be 0.5 and 2.5. Neither can pass the other
when moved alone. Nevertheless the order is unresolved.

## A scan of lower endpoints

Use formal positions immediately inside the intervals, before and
after all actual interior keys, distinguishing ties by ID. Points
use the same position twice. Write lᵢ,uᵢ for these positions.
An upper slot comes before its boundary point and a lower slot
after it. Comparisons of slots are free. Write fᵢ(S) for the marginal
of i over S.

Scan x by increasing l. Write P for earlier keys and F for those
with uᵢ < lₓ. Stop at the first

    fₓ(F) > fₓ(P).

If none, return the lower-order increments. Indeed fₓ(F) is an
upper bound on the true increment, and the sums coincide by telescoping.

At a stop add P − F to F in increasing order of upper slots.
Choose a step y where the marginal of x drops strictly. Write S
for the set just before this step. Thus

    fᵧ(S) > fᵧ(S + x)

by symmetry of the second difference. Also fᵧ(P − y) = fᵧ(S).
To see this, in the restriction to P the lower order achieves all
individual upper bounds. Every legal order on P therefore does too.
We may place y last since all other lower slots in P precede lₓ
and lₓ < uᵧ. Thus fᵧ(P − y) achieves the upper bound. All forced
predecessors of y lie in F ⊆ S ⊆ P − y, giving the equality.

Fix the others arbitrarily. Put x at its lower slot. With y early
its predecessors lie in P − y. With y late they contain S + x.
Hence its marginal drops strictly. These placements are possible
even if x is a point. A y chosen this way cannot be a point.
Formal endpoint placements only specify strict orders and can
always be realised by inserting in the corresponding gaps.

## Learning a certificate without being told the answer

Here is a general comparison reduction. Fix any prior. A hidden
record R specifies for each noninitial key one of the following.

* An open interval containing its true position, with endpoints
  on the **initial** point chain or sentinels.
* A requirement to promote it to a point, meaning learn its actual
  place among the other points. The record need not give that place.

Assume that fixing all required points at their actual positions
and keeping the other keys anywhere inside their record intervals
preserves every answer along the actual conversation. A different
record is allowed on each input. The solver never sees the record.

For each key provide a sequence of comparison procedures that
eventually promotes it. A step can also learn a smaller interval.
On an input requiring promotion of i, let cᵢ be the sum of posted
step prices up to and including promotion, otherwise zero. Posted
prices must be known before the step. Assume that for every partial
execution the total actual cost is bounded by a constant times the
sum of prices actually attempted plus an overhead B. Promotion
success and step index must be intrinsic to the key and input,
unless already promoted, so a required key still owes all steps
through the one now attempted.

**Reduction.** After initial preparation the whole interaction costs

    O(n + H(R) + E[B + Σ cᵢ])

expected comparisons. The record entropy may be conditioned on
the initial public data. The posterior calculations are free.
Use a finite prior on orders and finite records, or take their
induced finite law. No test of a key against a numerical value
is allowed.

Maintain the known intervals, always intersecting new bounds.
Use auxiliary comparisons for posterior updates but ignore their
extra constraints when testing the witness. If a request has a
witness pair, then for **every** consistent record at least one of
the two keys needs promotion or has a strictly tighter lower or
upper endpoint than currently known. Otherwise fix all other keys
at their actual positions and apply the witness inside the record.
This would change a certified answer. Already known points have
no outstanding requirements.

One of these six events has posterior probability at least 1/6.
For promotion attempt the next step. In conditional expectation
its price is at most six times that price charged only on records
requiring this promotion. Total expected posted prices are thus
at most six times the expected certificate bill.

For a tighter upper bound take a median among the proposed tighter
upper endpoints, weighted by posterior mass. Test the key against
this point. At least 1/12 mass requires an endpoint at least as
tight as the test, so a failed test rules out that mass. At least
1/12 requires a still outstanding endpoint no tighter than the
test. Success discharges that requirement. Reverse for a lower
bound. If failure has probability below 1/24 the expected number
of actual requirements discharged is at least 1/24. These events
can be charged only once per endpoint. Otherwise the answer reveals
a constant amount of information about R. Indeed conditional on
the first 1/12 mass success is certain, contributing at least
(1/12) log₂(24/23) bits by the relative entropy formula for mutual
information. The chain rule charges all such steps to H(R).

Use deterministic choices given the public history, including
requests. Client information can only reduce the remaining entropy
on average. On impossible histories sort. Every endpoint probe
tightens an interval or establishes a point and promotion steps
are finite, so the algorithm always finishes each request. Return
an answer only when the lower scan certifies it, even on orders
outside the support.

## Verification

[IntervalWitness.lean](../../LinearMatroid/IntervalWitness.lean)
checks extraction of the strict step, the two-placement inequality
for integer polymatroids and the supporting sum and median arithmetic.
The interval scan invariants, probability and algorithm arguments
are written proofs. [A small test](../../scripts/check_interval_witness.py)
enumerates all legal permutations for each of 2,000 random five-key
examples and checks 39,857 placements of the other keys.

[Independent keys](ADAPTIVE_PRODUCT.md) supply the chain, promotion
steps and short records for a concrete application.
