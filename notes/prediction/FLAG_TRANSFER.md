# Using solvers for hidden matroid minors

[Two releases for bounded blocks](../projections/BLOCK_ATOMS.md) improve the exception allowance in the linear regime.

[Screening a face](FACE_SCREEN.md) lets us use just the cheap blocks and abstain on the remainder.

Suppose someone looking at the sorted input sees a sequence of easy
matroid problems. Can we use those algorithms without being told the
sequence, or even which labels belong together?

Here is a sufficient condition. It replaces uniform blocks in the
[sorted sample theorem](FLAG_SAMPLE.md) by minors with internal
dependencies. A sample recovers approximately the right groups.
Taking their medians and repairing **one count per group** then
recovers a matroid close to the hidden direct sum on *every* order.
This last quantifier lets us choose a solver by unweighted search.

## Bound

Use n ≥ 2, strict cheap-first orders with public tie breaking and
free unweighted computation. Write C(A) for optimal worst-input
expected comparisons for exact Las Vegas optimisation on A. Put

    l = ⌈log₂(2n)⌉, H = 1 + log* n, F = H ⌈log₂(2H)⌉².

Fix public offsets wᵢ in [0,1] on a common rational grid of polynomial
denominator, for instance all zero. Fix 0 < η ≤ 1/2 rational.
A description P is an ordered partition of the labels. Give its blocks
X nondecreasing rational levels θ_X in [−1,1] of denominator ≤ n.
Write pᵢ = wᵢ + θ_X for i in X and require 0 ≤ pᵢ ≤ 1.

Let M_X be the restriction to X after contracting all preceding blocks,
with rank r_X. Charge the smallest nonnegative **integer** e_X giving

    |r_X(X) − p(X)| ≤ e_X,
    r_X(S) ≥ p(S) + η min(|S|, |X−S|) − e_X       for every S ⊆ X.    (1)

Here p(S) is a sum. Thus a balanced cut must have substantial spare
rank above the forecast. We also charge k deletions to make the actual
input visit blocks in order, leaving all labels in the rank calculations.
Set h = k + Σ e_X. Singletons at level zero always give h ≤ n.

**Theorem (written proof).** One algorithm uses expected comparisons

    O(n + min_P [ Σ_X C(M_X) + F h l² / η ])                         (2)

on each input. It always returns the exact optimum. No description,
cost or deletion bound is supplied. The grid exponent is fixed.
In particular at fixed η a total defect of n^(1−ε) and linear-cost
local solvers suffice for expected linear comparisons. The conclusion
also holds if one can solve the direct sum jointly in that budget.

This can apply even when selection within each block makes linearly
many mistakes. For example take the direct sum of m parallel pairs
and truncate its rank to m/2 for even m. Use one block with pᵢ = 1/4.
Its rank on s labels is at least min(s/2,m/2), giving (1) at η = 1/4
with zero defect. Selecting the cheapest m/2 labels can take both
members of m/4 pairs. Comparing the pairs then selecting among their
winners solves the block in linear comparisons. This example illustrates
the condition. The direct sum in the theorem is on the **hidden
minors** and need not equal the original matroid.

## Recovering an unordered partition approximately

Here are details of the changes to the [sample proof](FLAG_SAMPLE.md).
For descriptions P,Q of block charge at most h each, interleave their
block scans, maintaining the union of everything seen. If S ⊆ X is
the part already seen when P visits X, diminishing returns bounds the
rank increment by

    r_X(X) − r_X(S) ≤ p(X−S) + 2e_X − η min(|S|, |X−S|).

Use q on the other side. Merging by level charges each label the
smaller price because the offset is shared. Thus Σ min(pᵢ,qᵢ) ≥ r−4h
for full rank r. Both totals are at most r+h, so Σ max(pᵢ,qᵢ) ≤ r+6h.
Consequently

    ‖p−q‖₁ ≤ 10h,   η Σ min(|S|, |X−S|) ≤ 10h                        (3)

where the second bound holds for **any** interleaving, on both sides
together.

There are at most (2n)^O(1+h/η) possible unordered partitions.
To see this, on each block raise coordinates from zero up to their
individual caps pᵢ subject to the local rank inequalities, one at a
time as far as possible. Then repeat uncapped. A blocked coordinate
lies in a tight set which stays tight. Tight sets are closed under
union and intersection. The second pass therefore gives a fractional
base z. The first-pass deficit is p(T)−r_X(T) ≤ e_X on the union T
of tight witnesses of clipped coordinates. The second pass adds at
most 2e_X. In particular ‖z−p‖₁ on this block is at most 3e_X.

Every z-tight set has smaller side of size at most 4e_X/η by (1).
Hence any chain of such sets has O(1+e_X/η) members. Each positive
first-pass raise stopping short of its cap strictly grows the union
of tight witnesses, as does each positive second-pass raise within
that pass. Zero raises short of the cap need care when pᵢ is tiny.
For their set B, p(B) ≤ e_X. For any U ⊆ B of size at most |X|/2,
apply (1) to X−U and use r_X(X−U) ≤ r_X(X) to get

    η |U| ≤ p(U) + 2e_X ≤ 3e_X.

Taking up to half a block proves |B| = O(1+e_X/η). At zero defect
nothing changes. Thus d = z−p has O(h/η) nonzeros, each with polynomially
many possible values by the common grid within each block.

For each possible level λ maximise

    λ|S| + w(S) + d(S) − r(S).

The score is at most the sum of local scores by diminishing returns.
For Z = X ∩ S a local score is at most (λ−θ_X)|Z| with equality
exactly for z-tight Z. Whole-block prefixes up to and through the
tied level attain the upper bound obtained by taking all strictly
lower blocks and no strictly higher ones. The difference of largest
and smallest maximisers identifies the tied group. Within it, classes
inseparable by maximisers refine the blocks, and their traces within
each block come from a union- and intersection-closed family of tight
sets. Its number of classes is at most its maximum strict chain length
in steps, by taking the ideals of the membership implications as in
[Section 2](FLAG_SAMPLE.md#decode-the-blocks-from-cuts). Thus at
zero defect each block is recovered exactly. On defective blocks list
O(h/η) pairs of labels to merge classes. Together with d this proves
the count, with no need to encode the order of tied blocks.

In a cell X ∩ Y of size c mark min(c,|X|−c) fixed labels. If the
sample agrees with both block orders after ≤ h deletions each, it
hits O(h/η) marks. Indeed sweep immediately before and immediately
after touched Y's in two separate interleavings, using (3) and the
[disjoint interval argument](FLAG_SAMPLE.md#3-what-the-sample-order-constrains).
The same holds with P and Q exchanged. The [simultaneous sample
argument](FLAG_SAMPLE.md#4-choose-one-sample-for-all-budgets) now
gives a fixed sample of size O(n/l) for which at most O(h l²/η)
labels are marked in total in either direction. Use integer budgets
1 through n. At h = 0 the zero shift uniquely determines the partition.

Sort this sample and choose Q minimising block charge plus sample
deletions. For every true witness P of cost h ≤ n the preceding
estimates apply. Keep just the cells that are strict majorities of
**both** incident blocks. They form a matching. Each discarded cell
is fully marked in at least one direction.

## Recovering the minors without sorting their blocks

Find one median in each Q block by linear selection. Let σ be the
implicit ordering of Q blocks by these keys. In the matched cells
remove also the k labels witnessing the true order of P. Discard
the remainder of any Q block whose surviving cell is no longer a
strict majority. This at most doubles the number removed, giving

    b = O(h l²/η)

exceptions. Neither the matching nor the exceptions need be known.
Each retained block's median lies between its first and last surviving
labels in the actual order. Thus the surviving cells occur in precisely
the same block order under σ and P.

Write A for the direct sum of P minors and N for that of Q minors
**in σ order**. For any order t, running greedy on A or N amounts
to stably grouping t in the corresponding order and running M.
Outside those same b exceptions the two grouped orders agree, even
if t would give entirely different medians. By [inversion matching](../exchanges/INVERSION_MATCH.md),

    max_t |G_A(t) △ G_N(t)| ≤ 2b.                                    (4)

For the actual order u, also |G_M(u) △ G_A(u)| ≤ 2k.

Forecast one count per Y in Q by its rank increment in Q's original
description. The target count is its increment in σ. The total
absolute error is at most

    h + 10h + 2b + h + 2b.

Indeed move from the forecasts to q totals, then to p totals by (3).
To compare p with G_A(u) on Q blocks, each exception contributes at
most one and each retained cell inherits its P block discrepancy plus
at most the number omitted from that P block. Finally use (4).

Apply [sparse count repair](../repair/PRICE_ROUNDS.md) with every
label of Y assigned the same median key and public internal ties.
Counts are independent of that tie rule. This costs expected
O(n + F(h+b)). **The exact counts determine N.** Enumerate M bases
with these counts. They saturate every σ prefix since the counts
telescope to its rank. Therefore their restrictions to each Y are
local bases, and conversely any combination of local bases is such
a basis, by successive contraction. This enumerates the bases of N
without learning σ.

## Transferring a cheap solver

Even N might be hard. Search all matroids J on the labels for one
minimising

    C(J) + F max_t |G_J(t) △ G_N(t)|.

Everything in this search is unweighted. C is a finite game value,
computed by a rational linear program on correct comparison trees
without repeated queries. Random tapes can be fixed simultaneously
on all finitely many inputs outside a null event, and redundant
queries removed. The hidden A is an admissible competitor of value
at most Σ C(M_X) + 2Fb by (4).

Run the chosen solver on u with fresh coins. Its answer differs from
the desired basis by at most its displayed distance plus 2b + 2k.
Use sparse count repair again, now with individual keys. Adding
costs proves (2). For h > n the bound follows already by comparing
to the singleton description, which costs at most n in defect.

[Lean](../../LinearMatroid/FlagTransfer.lean) proves the injection
underlying (4) from the actual greedy rank definition, as well as
the sweep budget and discarded-cell inequalities. The sampling,
count recovery and overall algorithm above are written proofs.

## What would still have to be proved?

There is a quantitative test against the [local record prior](LOCAL_RECORD.md).
Let R be the largest optimal rate per label through size N. Take the
single prior guaranteed there on n ≤ N labels. Write B(u) for the
right hand side of (2) without the O, divided by n. For every t ≥ 1,

    Pr[B(u) ≤ t] ≤ O(t/R).                                          (5)

Indeed cap our solver at twice its promised expected budget for rate
t, rounding up. Conditional on any qualifying input it finishes with
probability at least half by Markov. On completion it certifies all n
memberships. The record bounds the expected number certified by
O(t n/R). This proves (5) even though the winning description can
depend on the full input. Offsets can depend on the prior. The same
argument permits choosing offsets after O(n) comparisons, charging
those comparisons in the cap and fixing a common grid bound.

Thus it would suffice to find, on every putative sequence of records
with R tending to infinity, descriptions of rate o(R) on even a
constant fraction of the mass. There is no requirement to describe
the rest. Conversely (5) is only a necessary property of such records.
An input without a good description gives no lower bound on its own.
In particular a one-block description may just charge C(M) again.
