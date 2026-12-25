# Transferring completion charges to true thresholds

Branch `wild-labels`. This answers a question in `FOR_CLAUDE.md`:
the charges of `PRODUCT_EXACT.md` section 1 are thresholds in the
endpoint completions L and R, not thresholds in the true order; can
they be transferred, or is there an obstruction? Both, and the line
between them is whether brackets cross.

Model as everywhere: the matroid is known, only comparisons cost.
Everything here is pointwise (one fixed order, no probability) and
elementary. Confidence in the four statements: high; each is a few
lines and is checked by brute force in `check_transfer.py`.

## Setting

As in `PRODUCT_EXACT.md` section 1: a sorted chain of points; every
other active label i has an open bracket (lo_i, hi_i) between chain
points or sentinels containing its key; L parks each label just above
its lower boundary, R just below its upper boundary, ties by ID;
best_i = Y_i(R, l_i), worst_i = Y_i(L, r_i); i is *undecided* when
best_i = 1 and worst_i = 0.

Write P(t) for the set of labels other than i whose true key is below
t. The *true threshold* τ_i is the first t at which P(t) spans i; it
depends only on the true order of the other labels. Say τ_i *lies in
the bracket* when P(lo_i) (with the boundary point) does not span i
and P(hi_i) does.

Unfolding the definitions, the predecessors of i that matter are

    A_i = chain points ≤ lo_i  ∪  {e : hi_e ≤ lo_i},
    B_i = chain points < hi_i  ∪  {e ≠ i : lo_e < hi_i},

and i is undecided exactly when A_i does not span i and B_i does.
Always A_i ⊆ P(lo_i) and P(hi_i) ⊆ B_i.

## 1. Partition brackets: the transfer is exact

Call the brackets a *partition* when no bracket contains a boundary of
another, so that any two brackets are equal or disjoint.

**Claim.** With partition brackets, i is undecided if and only if τ_i
lies in the bracket of i.

Proof. A label below lo_i has its bracket below lo_i, so A_i = P(lo_i).
A label whose bracket starts below hi_i ends at or below hi_i, so
B_i = P(hi_i). ∎

So in this case the number of undecided labels, which identity (1)
writes as a sum of charges in two artificial orders, is a statistic of
the true order alone:

    #undecided = #{ i : τ_i lies in the cell of i }.

Each individual charge can still sit on a different label than the
true one (the ID tie-break moves it among cellmates); only the sum
transfers.

## 2. Crossing brackets: a sandwich between a deletion and a contraction

Let W_i be the labels whose brackets contain lo_i or hi_i in their
interior (the *crossers* of i).

**Claim.** If i is undecided then P(lo_i) − W_i does not span i, and
P(hi_i) ∪ W_i spans i. In words: the threshold of i in the true order
of M \ W_i is not below the bracket, and its threshold in the true
order of M / W_i is not above it.

Proof. A label below lo_i that does not cross lo_i has hi_e ≤ lo_i, so
P(lo_i) − W_i ⊆ A_i. A label in B_i above hi_i has lo_e < hi_i < hi_e,
so B_i ⊆ P(hi_i) ∪ W_i. ∎

This is the quotient sandwich of `QUOTIENTS.md` once more: thresholds
in M / W ≤ thresholds in M ≤ thresholds in M \ W, and a completion
charge can sit anywhere between the outer two.

A cruder corollary that avoids minors: with

    lo*_i = min(lo_i, min{lo_e : hi_e > lo_i}),
    hi*_i = max(hi_i, max{hi_e : lo_e < hi_i}),

undecided implies τ_i ∈ (lo*_i, hi*_i), the *star* of the bracket.

## 3. The obstruction

A per-label transfer with a constant loss is false as soon as one
bracket crosses.

Take a label w, chain points c₀ and c₁ independent of it, and s
parallel copies of w. True order: w, c₀, the copies, c₁. The copies
have the bracket (c₀, c₁); w has the whole line.

Every copy is undecided: R parks w at the top, so nothing below spans
a copy, while its cellmates do. But every copy has its true threshold
at w, far below its bracket. So s labels are charged and none has its
true threshold in its own bracket. Narrowing the bracket of w to its
true cell decides every copy.

The undecided verdicts here are *correct* for the information held: a
tree that knows only the brackets cannot rule out that w is above the
copies. The example shows that the true order can be much easier than
the bracket system admits, and that the difference is carried by the
crossers. It does not show a lower bound.

## 4. How many cells can a crosser spoil

On the lower side the damage is limited by rank, not by the number of
labels.

**Claim.** Let i₁, …, i_m be undecided labels with pairwise disjoint
brackets, listed upwards, each with P(lo) spanning it (so the transfer
fails on the lower side). Let W be the set of all labels crossing some
lo_{i_j}. Then m ≤ r(W) ≤ |W|.

Proof. Put ρ_j = r(A_{i_j} ∪ W) − r(A_{i_j}). The sets A_{i_j} increase
with j and A_{i_{j+1}} contains i_j. Each i_j lies in the span of
P(lo_{i_j}) ⊆ A_{i_j} ∪ W but not in the span of A_{i_j}; adding it to
A raises r(A) and not r(A ∪ W). By submodularity nothing else added to
A raises ρ. So ρ falls by at least one per label and starts at most
r(W). ∎

**The upper side is the same.** Let i₁, …, i_m be undecided labels
with pairwise disjoint brackets, listed upwards, none spanned by its
true prefix P_j = P(hi_{i_j}) (so the transfer fails on the upper
side), and let W be the labels crossing some hi_{i_j}. Then m ≤ r(W).
Indeed B_{i_j} ⊆ P_j ∪ W spans i_j and P_j does not; the P_j increase
and P_{j+1} contains i_j, because the brackets are disjoint; so
r(P_j ∪ W) − r(P_j) falls by one per label exactly as before.

So k crossers spoil at most k disjoint *cells* from below and k from
above, but, by section 3, possibly every label in such a cell.

## What this suggests

1. Where an algorithm can afford partition brackets (one chain, every
   label bracketed by adjacent chain points of the same scale), the
   stage cost is the pointwise quantity of section 1, and the
   entering-state count of `PRODUCT_EXACT.md` section 4 could be
   replaced by a statement about τ_i, which is a function of the other
   keys only. Under independence, the chance that key i falls in the
   cell containing τ_i is at most the largest cell mass of its law,
   provided the cells do not depend on key i.
2. With non-identical laws the brackets necessarily cross, since each
   label is located against witnesses of its own quantiles. Then the
   honest per-stage bill is: labels whose true threshold is in their
   own bracket, plus whole cells spoiled by crossers, at most r(W)
   from below. A label with a wide bracket is cheap to count but can
   be expensive to leave unresolved.
3. For the pointwise target of `FOR_CODEX.md` section 7 (bound the
   cost by Q of `ORDER_ENTROPY.md`): partition stages are exactly the
   stages whose cost is readable from the true order.

## Check

`uv run python check_transfer.py SEED TRIALS` tests identity (1), the
claims of sections 1 and 2, the star corollary and the example of
section 3 on random binary matroids with 5 to 11 labels. Seeds 1 and
7, 4,000 instances each (about 24,000 bracketed labels each): no
failure; about 650 undecided labels per run had their true threshold
outside their own bracket, all in non-partition instances. Section 4
is tested on both sides for one greedily chosen disjoint family per
instance (about 520 spoiled cells per run, bound never exceeded).

[Lean](LinearMatroid/Transfer.lean) checks the rank steps: `spoil` (a
label free over A but spanned by A ∪ W lowers r(A ∪ W) − r(A) by one,
given the instance of rank monotonicity it needs), `mono` (adding a
label to A never raises it), and the two monotone halves `below` and
`above` of the sandwich, and `count`: a chain of m failed labels,
each joining the gathered set after it fails, has m at most the
starting excess. The chain in `count` adds only the failed labels;
interleaving other noncrossing labels is covered by `mono` but not
assembled into one statement. The identification of A_i and B_i with
prefixes remains a written proof.
