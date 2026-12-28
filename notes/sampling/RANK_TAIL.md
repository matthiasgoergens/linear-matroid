# How much can a contraction still change after a cheap prefix?

The [two selections on pairs](PAIR_KERNEL.md) survive additive
errors in the rank table. A uniform additive rank error need not
control greedy answers in general, even [an error of one](../trees/RANGE_RELEASE.md#why-not-skip-the-low-bands-by-rounding-the-query).
Here we use the monotonicity of the rank difference for a contraction.

**Result.** Take 4h pairs on n = 8h labels of rank 4h. Write r for
rank and identify a collection of j pairs with its union. Assume only that for every such union X with h ≤ j ≤ 3h,

    |r(X) − (j+h)| ≤ e.                                        (1)

For integral e ≥ 0, O(n) deterministic comparisons give 3h predicted
losers with at most 42e errors, and likewise 3h predicted winners.
The lists may conflict. There is also an exact version. With expected

    O(n + e L (1+log L))                                      (2)

comparisons we certify at least 3h−42e labels of each kind, leaving
one ordinary minor on at most 2h+84e labels. Here L ≥ 2 is any common
per-label expected comparison bound for the auxiliary minors. One
can take L = O(H log²(2H)), H = 1+log* n, by [FLOOD](../general/FLOOD.md).

Thus even for growing errors up to order n/(H log³(2H)) the exact
reduction costs expected linear comparisons. It does not charge for
solving the final minor. That problem can be arbitrary even at e = 0.
All unweighted work is free.

## 1. A test on arbitrary matroids

Minimise in a strict order. Take sets W,J,H and a set V containing
W ∪ J. W and J are disjoint. H may meet either. Let P ⊆ J be the
targets. All of W must be cheaper than every target. There is **no**
requirement on comparisons between W and J outside P.

Scan J twice in its true order, first after contracting W, then
after contracting W ∪ H. Treat already contracted labels in J as
loops. Write U and D for the respective sets of winners. Define

    Δ(X) = r(X) + r(H) − r(X ∪ H).

Then for the global optimum G,

    |G ∩ P| ≤ |U ∩ P| ≤ |D ∩ P| + Δ(V) − Δ(W).                 (3)

Indeed on a target the first scan uses only cheaper predecessors,
so every global winner there survives. Further contraction can
only remove winners. Subtracting the two ranks gives exactly

    |U − D| = Δ(W ∪ J) − Δ(W).

The function Δ is nondecreasing by diminishing returns. This proves
(3). The same count works if each target uses its own local test in
the second scan, allowing *fewer* predecessors, since that can only
increase the right side.

For example, find a list of local rejections after contracting H
using small groups. Take the first k rejections by selection and
collect their witnesses in W, all no more expensive than the last
selected rejection. If the witnesses include those k labels and
prove all k rejections within W after contracting H, then

    Δ(W) ≥ k − (|W|−r(W)).

Test the remaining rejections on groups in J disjoint from W.
If they still reject after contracting H then just the unused
part of the rank difference, plus the witness nullity, bounds the
errors. The algorithm need not know the internal order of W.

**Exact check.** If a prediction for U is available with error at
most k' in symmetric difference, [repair it](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
on the single minor with ground J. Cost is O(|J| + k' L (1+log L)).
Every target outside the recovered U is now a certified global loser.
This check needs no search for errors in the rest of the ground set.

## 2. Construct two reference contractions without comparisons

Assume h > 6e. Otherwise the numerical error allowance covers all
targets and we can leave everything undecided in the exact version.

Start any context with h pairs. While some outside pair adds two
ranks, add it to the context. At most 2e pairs are added. After k
such additions the rank is at least 2h−e+2k and at most 2h+k+e
by (1), so even the first step past 2e is impossible. The final
context has rank at most 2h+3e. Over it every pair adds at most
one. We use this construction several times.

Split the pairs arbitrarily into two halves. For each half start
a context with h pairs in the opposite half and grow it as above.
Use this reference contraction for each pair in the given half.
Compare the pair. Choose its cheaper member if that member is a
loop after contraction, otherwise choose the more expensive one.
This always chooses a local rejection. With a loop we use just that
label as its witness set. Otherwise we use both members. Pairs
absorbed by the context count as loops.

Find the h cheapest candidates by deterministic selection. Call their
pairs A. Take W to be the union of their witness sets. All members
of W are cheaper than every remaining candidate. The 3h remaining
candidates are our predictions of rejection.

## 3. Analyse h targets at a time

Split the remaining pairs arbitrarily into three chunks of h pairs.
Fix one chunk J and take V = A ∪ J, a union of 2h pairs. Start
another context H with h pairs outside V and grow it. Thus H ∪ V
contains a union of 3h pairs, even if growth added pairs in V.

**Changing contexts.** Except for at most 8e pairs of V, the local
rejection still works over H using the very same witnesses. To see
this compare H with one reference R. A pair inside H is harmless.
At most 2e assigned pairs lie inside R, since its initial pairs
belong to the opposite half. Outside both, a pair still adding one
over H ∪ R has identical local dependence in both contractions.
In each context it added at most one, hence exactly one. Any nonloop
there spanned the pair, so it cannot have become a loop over the
union. Loops persist.

At most 2e outside pairs add zero over the union. They can all
be added without changing its rank. If the union has j pairs then
j ≤ 2h+4e. Even the first 2e+1 zero additions would stay within
3h pairs and contradict (1) by comparing the two endpoint ranks.
This gives 4e exceptions per reference. Write b_A and b_J for the
exception counts in A and J, so b_A+b_J ≤ 8e.

**The remaining rank difference.** W has nullity at most e since
it lies in A, of rank at least 2h−e. In the contraction by H, each
nonexceptional witness set in A contains a dependency. These sets
are disjoint, so subadditivity gives

    Δ(W) ≥ h − b_A − e.

On the other hand

    Δ(V) ≤ (3h+e) + (2h+3e) − (4h−e) = h+5e.

Apply (3) with P the h candidates in J. In D each nonexceptional
target loses by its loop or its cheaper mate, even if W has already
been contracted. Thus

    |U ∩ P| ≤ b_J + Δ(V) − Δ(W) ≤ 14e.

This bound is simultaneous for all three chunks with their own H.
The predictions themselves used only the two original references.

**Recover U exactly.** It has at least h−4e elements. Indeed
r(H ∪ A) ≤ 3h+3e by (1), while r(H ∪ V) ≥ 4h−e. Contracting just W
before J leaves at least this difference. Hence the h noncandidates
in J predict U with symmetric difference at most

    h − |U| + 2 |U ∩ P| ≤ 32e.

The exact check in section 1 now applies. The three chunks lose
at most 42e certificates in total. The dual obeys (1) with the
same e by the complement rank formula. Reverse the order and repeat
there. The certified winner and loser lists cannot conflict. Contract
the former and delete the latter.

## Scope and verification

The test (3) needs no pair assumption. In particular a preparation
can use any comparison transcript to search for a large target set
with a small remaining rank difference. This supplies a way of
scoring [noisy partial answers](../certificates/NOISY.md) from unweighted ranks.
The pairing theorem gives a sufficient structural condition, with
no claim that an arbitrary matroid has such a partition.

[Lean](../../LinearMatroid/RankTail.lean) proves (3) on the actual greedy
rank scans, including when H meets J, and checks the growth, exception
and per-chunk arithmetic. The construction of the contexts, the
assembly of the witnesses and the repair application are written
proofs. [The checker](../../scripts/check_rank_tail.py) compares both local scans
to full greedy on perturbed uniform sums and lifted pairs. It varies
the quota by one and optionally transposes two labels. Either change
alters each union rank by at most one. Run
`python3 -B scripts/check_rank_tail.py`.
