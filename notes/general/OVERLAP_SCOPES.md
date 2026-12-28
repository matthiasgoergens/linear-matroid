# Overlapping groups and much wider hidden rectangles

A label can take part in many different competitions. We can try
all of them and let the proof choose a different one for each
disagreement. This extends [hidden rectangles](HIDDEN_SCOPES.md)
in two ways at once. The cost of overlaps depends on **total**
volume, and the induced matching bound can grow exponentially
in the average number of copies, up to a logarithmic loss in the
exponent.

Write V for the number of labels using m keys with public tie breaks,
x = V/m and L = 512 + ln x. All bounds are uniform over groupings
on dual minors. Costs count key comparisons, with free structural
search. We minimise.

## A sufficient condition

Use the [hidden rectangle condition](HIDDEN_SCOPES.md#a-sufficient-condition-for-linear-comparisons)
with the following changes.

* Instead of a partition, allow any list of subsets of total size at
  most dV. There is no bound on the number containing a particular
  label. Take d ≥ 1 with d = O(1 + x/L³).
* The joint menu still costs O(m log₂(2x)) bits. For the hidden
  induced matching bound t ≥ 1 it suffices that ln(2+t) = O(x/L).
* For each P,Q with more than V/192 changed winners, fix a matching
  of reversals before the preparation coins. In expectation at
  least γV **distinct** pairs must occur in the chosen rectangles,
  for a fixed γ > 0. As before, choose one joint menu entry and
  arbitrary hidden active rows and columns in each group in hindsight.
  All active edges must be true in P.

**Theorem (written proof).** Exact minimum basis takes expected
O(V/L) comparisons on each input. This gives O(n) on ordinary
inputs. The preparation itself can use expected O(V/L²) comparisons.

At x = 1 these growth allowances mean constants. Their purpose is
to keep hypotheses weak on the recursive instances. For example,
a procedure that makes more and more guesses about the grouping
as the number of distinct keys falls can now be used directly.

## 1. A tester can return a collection of trees

In [recursive rival discovery](../rivals/RIVAL_RECURSION.md#the-more-general-repeated-key-theorem)
allow each independent run to output trees of total size at most
dV, for any d polynomial in x with a constant prefactor. No label
appears twice in one tree. Score a matching by routing a subset,
assigning each scored pair to one tree. Width k applies separately
in each tree. Keep the same cost, logarithmic width and expected
score requirements, with exponent one.

Here are the changes to [one compression pass](../rivals/RIVAL_RECURSION.md#one-compression-pass).
Retain the same b, ε, α and q. Use window length l, block cutoff B
and number of discovery runs h given by

    l = ceil(4b ln(128d/ε)),
    B = ceil(1024 k d l / ε),
    h = ceil(ln(256 d l/(α ε))/α).

A draw always means a whole collection. Compare inside every block
of every tree of each draw. Use one retained set of labels per
direction shared by all trees of all q draws for that direction.
For each label use its best representative over **all** its blocks
in those draws. Propagate the lower representatives as before.

For clarity, here is the charge argument on a fresh collection.
Choose the best scoring graphs separately on its trees. For each
direction do the following.

1. Charge a label once if **any** fresh block improves its offer.
   Conditional on the retained set, each of q+1 independent draws
   offers one best value for that label, with a sentinel if absent.
   Only one draw can strictly beat all others. Expected cost is
   at most V/(q+1).
2. For every occurrence charge a missing full window of l positions
   as before. Its probability is at most exp(−l/(4b)) since labels
   are distinct in that block. Expected total is at most εV/128.
3. Charge live external failures by the
   [directed cut argument](../rivals/RIVAL_RECURSION.md#only-close-neighbours-need-to-be-sampled)
   in each tree. The first two tests ensure the global offer is at
   least as good as any local retained candidate for that occurrence.
   The proof of at most kl charges per directed cut therefore still
   applies. There are at most dV/B undirected cuts in total.

Delete globally charged labels in all trees and local charges in
their own tree. The first two charges in each direction and the
numerical bound 2kldV/B on the third are independent of the scoring
graphs. Their combined expected cost is below εV/4.

A surviving reversed pair can only be close in its assigned tree.
Per draw at most 2dVl distinct pairs are close anywhere. Thus at
most 2dVl/α pairs have probability at least α of being close in
some tree. The expected number of these missed by all h runs is
at most εV/128. A pair seen internally even once cannot reverse.
For any reversal matching the remaining low-probability pairs
contribute at most αV/2 in expectation over a fresh draw. Each
other scored pair can charge one endpoint or a missed pair. The
matching ensures distinct charges even across different trees.
This gives the same uniform compression bound, including when the
matching depends on the proxy.

Since ln b = O(L), we have h = O(L). The total number of internal
requests is O(dVB(h+2q)). Batching them on m keys costs expected
O(m(L+ln(2+k))). The [potential and repair proof](../rivals/RIVAL_RECURSION.md#close-the-recursion)
is unchanged.

## 2. Very small samples can carry expensive searches

We now construct such a tester. Round d,t up to integers. Fix
P,Q and their matching. After preparation assign each retained
pair to just one of its witnessing scopes. Restrict each hidden
rectangle to the endpoints assigned there. Its induced matching
bound is preserved. Independently choose source and target roles
per occurrence and restrict again. In expectation at least γV/4
assigned pairs remain. Condition on these choices and call the
remaining matching F. Fix ε = γ/32 with γ ≤ 1/2.

Sample each occurrence independently with dyadic probability p
between half and all of

    ε / (d x² t²).

This choice makes both pt and pd small. More importantly,

    ln(1/p) = O(L + ln(2+t)),
    t p d V ln(2/p) = O(m log₂(2x)).

The second estimate follows by substituting p and using boundedness
of ln(2+t)/t. Set M = m log₂(2x). For sample size s the joint
description and overhead of the [sample graph searches](HIDDEN_SCOPES.md#proof)
are O(M + s log₂(2+t)), of expectation O(M) since E s ≤ pdV.
Use probe depth

    ceil(C M/(pV))

for a sufficiently large constant C. Expected sampled exceptions
are at most εpV/64. Expected comparisons are O(dM) by multiplying
the depth by E s. This cancellation is why the sample can be so
small. Even when pV < 1 the bounds hold without rounding the
sample size up. The search does no work on zero arrivals.

Dropping assigned pairs touching chain members loses at most pV
in expectation. Apply the [open-gap test](SPARSE_SCOPES.md#2-why-the-gaps-are-safe)
to the assigned pairs in each scope. Exceptional labels cost at
most εV pairs in expectation. For failed tests there are at most
dV possible starts. Take k₀ = ceil(A/p²), so pk₀ ≥ 4t for large
enough constant A. The tail per start is O(p⁻² exp(−A/(512p))).
As d ≤ 1/p this sums to at most εV for sufficiently large A.
These tests use only active vertices of the assigned rectangles.

## 3. Forecast once per occurrence

Use the [two generator masks](HIDDEN_SCOPES.md#two-masks-of-generators)
and their private witnesses on each chain. The total chain length
is at most s. For positive s the extra description uses at most

    O(ts (log₂(2dV/s) + log₂(2+t)))

bits, zero at s = 0. By concavity and the estimates above the full
forecast menu has expected log size O(M). This includes only one
joint menu index. It never lists which scope owns each matched pair.

[Train and freeze](SPARSE_SCOPES.md#4-train-briefly-and-batch-the-remaining-comparisons)
on the at most dV occurrence rows with depth ceil(2d/ε).
The expected number of unresolved rows for the hidden record is
at most εV. The sequential training costs expected O(dM). The
frozen batch has at most dV times 2^O(d) requests on m keys, so
costs expected O(m(log₂(2x)+d)) by set maxima on pairs. All
these costs fit O(V/L²) since d = O(1+x/L³).

Return a separate [comb](SPARSE_SCOPES.md#5-build-the-tree-then-route-in-hindsight)
for each scope. Width k₀+2 has logarithm O(x/L). The four losses
leave expected score at least γV/8, counting distinct pairs.
Section 1 finishes the proof.

## Checks and remaining question

[Lean](../../LinearMatroid/OverlapScopes.lean) checks strict best-offer
uniqueness, the union of payment events and the scaled search
arithmetic. The [proxy stress test](../../scripts/check_rival_recursion.py)
includes 500 overlapping trials with a shared retained set and
counts each pair once per draw. It charges external failures directly.
The estimates and recursive theorem above are written proofs.

This still needs a way to find the groups for arbitrary matroids.
For instance if the only available relation on a scope is a private
matching, widening the scope alone can still leave almost all its
pairs outside a permitted rectangle.
