# Reusing a public partial order in adaptive searches

[Probing both keys](PAIRED_PROBE.md) removes the median tests and allows the public partial order to change between scans.

Suppose some comparisons have already been made. Can we stop
paying for dependencies they settle? For example, the two members
of a parallel pair may be consecutive in the true order. Comparing
them once is cheap. Finding their place among thousands of unrelated
pairs may be expensive.

Here is a partial-order version of [the hidden cut](ADAPTIVE_CUT.md).
It applies to an arbitrary sequence of adaptive greedy requests.
The witness still names just two keys, even if moving either one
in isolation is impossible.

## Statement

Work at a leaf of any preliminary comparison procedure. All laws
and entropies below are conditional on that leaf. Let P be any known
strict partial order respected by the weights, including its
transitive consequences. Keep P fixed throughout the searches.

Let T describe the realised conversation. For each request take
the strict need relation D of its answer as in the hidden-cut proof.
Form the following graph for this request, then take the union R
over the conversation.

    R = (D ∪ D P) ∖ P
    i (D P) j  iff  some k satisfies i D k and k P j.

Only one public step is needed, even if the two relations have
arbitrarily long alternating paths. For each key keep pointers to
the latest incoming and earliest outgoing neighbours of R when
present. Given the true order Π, require each pointer to cross
the hidden colouring C = (A,B) with probability at least 1/h.
As before, the colouring law may depend on Π.

**Theorem.** The additional expected comparison count is

    O(h (n + H(T) + I(Π_A ; Π_B | C))).

The deterministic solver uses the prior and h. It is correct on
all extensions of P. Preliminary costs must be added separately.
For a single matroid D consists precisely of the fundamental
exchanges from winners to losers. Indeed the exchange inequalities
suffice for the greedy answer and each violation precludes it.
These height-two relations have no further transitive consequences.

The outgoing pointer always belongs to D ∖ P for some request.
If i D k P j and i is incomparable with j then i and k are
incomparable in P and k comes earlier than j. The extra public
step can therefore matter only for incoming pointers. Reversing
the entire problem exchanges the roles of the two directions.

## The modified scan

Keep the actual search intervals of [the original algorithm](ADAPTIVE_CUT.md)
unchanged. Just for the scan, propagate lower boundaries forward
along P by taking maxima and upper boundaries backward by taking
minima. A point contributes its own position. Keep all points fixed.
Place lower slots just inside the resulting intervals and upper
slots just before their right boundaries, breaking ties in a linear
extension of P. Each point has one slot. Both slot orders respect P.
Write lᵢ,uᵢ for these slots and tᵢ for the actual position. We may
use a common refinement with all true interior positions strictly
between slots. Only the relative order of slots is needed publicly.

Scan by lower slot. For x write B for the preceding labels and

    Fₓ = {i : i P x or uᵢ < lₓ}.

This is a subset of B and of the true predecessors of x. Stop at
the first x with marginal fₓ(Fₓ) > fₓ(B). Without a stop all true
increments are bounded above by the lower-order increments, so
equality follows by summing.

At a stop, add B ∖ Fₓ to Fₓ in upper-slot order until the marginal
of x drops strictly on adding y. Write S for the set just before
that addition. Then y and x are incomparable in P, and

    lᵧ < lₓ < uᵧ,       fᵧ(S) > fᵧ(S + x).

The strict upper inequality follows from distinct slots and y
outside Fₓ. The marginal inequality is the symmetric second
difference. Return x,y.

## Why one of these keys needs work

Within B use the public relation consisting of P and all pairs
uᵢ < lⱼ, taking transitive closure. In any linear extension of
this relation every marginal is at most its bound fᵢ(Fᵢ). All
these bounds are reached in lower order by choice of x. Their
sum equals f(B), so **every extension reaches each bound**.

Both S and Q = {i in B : tᵢ < tᵧ} can occur immediately before
y in such extensions. For Q use the true order restricted to B.
For S start with Fₓ, an ideal since both slot orders respect P,
then use upper order on the remainder. Hence fᵧ(S) = fᵧ(Q).

For the actual request the marginal of y on its D-predecessors
equals its marginal on all labels except y and its D-successors.
Indeed D is transitive, and either set can occur immediately
before y in an extension of D. Each such extension reproduces
the answer by tightness. Thus at least one of the following holds.

* Some i D y lies outside Q. It precedes y in truth and therefore
  lies outside B. It cannot satisfy i P y. Hence i R y and
  tᵢ ≥ lₓ > lᵧ.
* Some y D i has i in S + x. Otherwise, if the first case also
  fails, diminishing returns gives fᵧ(Q) ≤ fᵧ(S + x) by the two
  equal extreme marginals, a contradiction.
  If i is x or i P x then y R x. Otherwise uᵢ < uᵧ by the scan,
  which rules out y P i, so y R i and tᵢ < uᵧ.

In the first case or the last subcase y has a true R-neighbour
inside its own original open interval. In the remaining case
y R x with overlapping slots. If both keys were ready in the
[freezing argument](ADAPTIVE_CUT.md#a-changing-chain-and-frozen-intervals)
for R, their original intervals would already force y before x.
Narrowing slots for the scan preserves that separation. Thus at
least one named key is unsafe or has a pending obligation.

This is all that the posterior algorithm needs. Compute safety,
frozen intervals and obligations on the **original** intervals
using R. Each update still changes just one of those intervals.
R is determined by T and public P, so both pointer tables still
cost at most 4n bits given T. The median and search accounts now
apply verbatim. In particular the proof never charges for the
number of public ancestors of a witness key.

## Local dependence and a connected example

Suppose the public order totally orders each of several groups.
Colour whole groups independently and fairly. Every residual
edge joins different groups, so h = 2 regardless of the requests.
If the groups are independent random vectors of keys conditional
on the public information, the mutual information term vanishes.
Arbitrary internal laws are allowed. More generally only the
restricted orders on the two unions of groups need be independent.
One can even choose the grouping at the preliminary leaf.

For example take k pairs in uniformly random block order with
independent fair internal flips. Compare within each pair. The
remaining random permutation restricts independently to disjoint
sets of pairs. Thus **any adaptive client** costs O(n + H(T))
in total by conditioning on these comparisons.

To see the difference for one connected matroid, impose capacity
one per pair and total capacity r = k/2 with k even and k ≥ 4.
Any two elements of different pairs lie in a circuit of size r+1
using distinct pairs. The winners are the first members of the
first r pairs. Given the winning set, both induced orders reveal
the same uniform permutation of those r pair names, since each
winner has a losing mate. The winner cut alone therefore charges
at least log₂(r!) bits. The preliminary comparisons and group cut
give O(n). This example also has a direct solution by selection.

The unresolved issue is how to find cheap preliminary comparisons
when the groups themselves are hidden. Requiring full internal
orders could be too expensive. The actual condition above only
tests the two residual pointers per key.

[Lean](../../LinearMatroid/PosetCut.lean) verifies the obstruction
from the scan inequalities and the two marginal equalities for
monotone natural-valued submodular functions. The slot construction,
equalities and entropy argument are written proofs.
