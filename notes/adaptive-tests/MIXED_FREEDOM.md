# When different blocks can straddle both bases

[Probe padding](PILOT_PADDING.md) embeds arbitrary two-basis problems with growing freedom in both orientations, yet every bounded-block forced majority test with q ≥ 3 predicts only a vanishing fraction of labels in expectation.

The [forest count](PILOT_FREEDOM.md#a-forest-bound-for-binary-matroids)
uses blocks disjoint from a common basis. Its numerical bound fails
for mixed blocks, even disjoint pairs whose individual deletion
preserves rank. There is a useful algorithmic replacement.

**On binary matroids, if many bounded groups can individually
reach a high pilot threshold, we can predict many winners with few
errors using just local minima.** We need no sample, no particular
presentation and no supplied bases. Even the groups may overlap.
The predicted winners can differ from the labels that could reach
the threshold.

## A mixed example

Take a cycle of m+1 edges, doubling m−1 of them in parallel. The
two single edges go to different bases, and each basis gets one
edge from every doubled pair. Use one block per parallel class.
Deleting any one block leaves a spanning set. Give every nonempty
block one local place and truncate at m in total. This is exactly
the graphic matroid, since a set using distinct classes contains
a cycle only if it uses them all. In the block model use one
hidden bit costing m to turn on, cancelling all local costs.

For q = m every label can win q copies when forced alone. Even
on a fixed order, the cheaper member of every doubled pair does
so whenever the other blocks are absent. This event has probability
(1−1/m)^m. Thus the expected number of positives is linear, while
the earlier O(sn/q) bound for blocks lying within the bases would
give a constant. In fact at most one of the m−1 pair minima
is a false positive. The first part of the following result
explains how to obtain such guarantees generally.

## Disjoint blocks

Use [freedom](PILOT_FREEDOM.md#a-pilot-is-an-extension-by-copies-of-whole-blocks)
in the sense of independent clones in extensions, with infinite
freedom for coloops. Mark a block B at x ∈ B if

    freedom of x in M ∖ (B − {x}) ≥ t.

This is necessary for x to win t copies in any exact presentation
with block B. It is an unweighted test. For binary matroids use
[Duke's component formula](https://oro.open.ac.uk/56903/1/354270.pdf#page=139).
Freedom cannot decrease under deletion of other labels. Keep
the independent clones, dropping other original labels. If those
labels themselves belonged to the clonal class, first replace them
by new names in the extension when passing to the restriction.

Suppose p marked blocks are disjoint, each of size at most s, on
n ≥ 1 labels. There is a deterministic algorithm predicting at
least p−b distinct winners, with at most sb false positives, where

    b = floor((n−1)/t).

It uses at most n weight comparisons on any order.

1. Greedily take a maximal collection of marked blocks whose joint
   deletion preserves rank. Write T for their union. A basis avoids
   T. In its fundamental graph each selected block has forest degree
   at least t by the [forest proof](PILOT_FREEDOM.md#a-forest-bound-for-binary-matroids),
   using just its one marked label. Since every forest edge has
   only one nonbasis endpoint, at most b blocks were taken.
2. Deleting any remaining block from M ∖ T now lowers rank by
   maximality. Shrink it to a minimal subset whose deletion still
   lowers rank, a cocircuit. Output the cheapest label of each such
   row. It wins in M ∖ T because everything cheaper lies in the
   complementary hyperplane. The rows are disjoint.
3. Restoring T can displace at most |T| ≤ sb of those predictions.
   Indeed all original winners outside T survive deletion, and
   rank cannot increase on deletion.

The small exceptional set T and the rows are known **before**
comparing weights. In particular this construction applies to
the largest structurally possible disjoint packing of marked
blocks, even if an intended pilot would choose its partition
adaptively after inspecting the weights.

## Overlapping witnesses on arbitrary matroids

Let m labels each have their own witnessing block of size at most s,
marked at that label. All blocks may differ. For a general matroid
replace b by the maximum, over restrictions N and bases I of N, of

    number of x outside I having freedom at least t in N.

This is the only structural parameter needed. It bounds the size
of the collection in step 1 on every restriction. Indeed, from
each selected block keep its mark and delete all its blockmates.
The common avoiding basis survives, and freedom at each retained
mark is at least t by deletion monotonicity. For binary M use the
previous b, by the forest count on singleton outsiders in every
restriction. More generally, if a class has many outsiders of large
freedom over one basis, this argument leaves that case open.

Let Z be the best guaranteed score of the options constructed below,
including abstention, where the score is the number of guesses minus
96 times the number of false positives. Put c = 1+96s. We obtain

    96m ≤ (c^s − 1)(Z + c b).                                (1)

The algorithm plans at most s rounds **without any comparisons**,
then runs just one set of disjoint minima, using at most n comparisons.

Start with no labels suspended. In round i let h_i be the number
already suspended. Keep every surviving mark, intersecting its
witness with the remaining ground. It stays a witness by deletion
monotonicity. Take a maximal disjoint packing of p_i current
witnesses. The preceding method on this restriction gives a plan
with at least p_i−b guesses and at most h_i+sb mistakes after all
restorations. Record this guaranteed score using the known sizes.
For the next round suspend the union of the **whole packing**,
not just T from step 1.

Every surviving witness shrinks by at least one by maximality of
the packing. After s rounds all initial marks have been suspended,
so h_s ≥ m. We have

    p_i ≤ Z + 96h_i + c b,      h_{i+1} ≤ h_i + s p_i.

Multiply the second inequality by 96 and add Z+c b. This gives

    96h_{i+1} + Z+c b ≤ c (96h_i + Z+c b).

Iteration proves (1).
Only the selected plan is executed. All unweighted choices and
searches are free in the comparison model.

## Consequences for the general problem

For fixed s and δ > 0, if m ≥ δn in a binary matroid, a sufficiently
large **constant** t depending only on s,δ already gives positive
linear score. For example take t ≥ c(c^s−1)/(48δ). This covers a
union of opportunities across different exact presentations, even
if no one presentation works well. It also suffices if the witnesses
exist in the reversed dual, with the guesses then predicting losers.

On any minor- and dual-closed binary class where this condition in
either orientation holds on every sufficiently large member, the
[noisy partial answer reduction](../certificates/NOISY.md#accumulating-guesses)
therefore gives exact expected linear comparisons. The guesses are
independent in the chosen orientation since they all win together
in one restriction. Small instances can be sorted. For arbitrary
matroids the same argument works whenever b is sufficiently small
relative to m, as quantified in (1).

The unresolved case is substantial. Highly connected binary examples
can have no such marks for any fixed s and t ≥ 2. Conversely, a
uniform matroid of half rank can have a linear number of high-freedom
outsiders over one basis. It is easy by selection. The conclusion
here is that mixed blocks alone cannot explain an advantage of exact
high-threshold pilots over local predictions on binary instances
where every such prediction has negligible score.

## Checks

[Lean](../../LinearMatroid/MixedFreedom.lean) verifies row nomination,
restoration via the earlier suspension lemma, and the packing and
round estimates. The forest step, structural constructions and use of
the noisy reduction are written proofs. The [checker](../../scripts/check_mixed_freedom.py)
computes components by additive rank cuts, checks overlapping rounds
and restoration on small binary inputs, and checks the doubled cycle
through rank six.
