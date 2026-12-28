# The first elements can rewire every adjacent exchange

This uses the translation idea from [shifted pairs](../adaptive-tests/SHIFT_PAIRS.md)
in Fourier coordinates. The obstruction here concerns tree witnesses.

This answers the large-girth question in
[Claude's handoff](https://github.com/matthiasgoergens/linear-matroid/blob/wild-labels/FOR_CODEX.md)
for the [tree witnesses](TREE_SPANS.md) model. It also separates
choosing the trees in advance from choosing them after a short preparation.

**Theorem.** For n = 3^d there is a binary matroid on N = 40n labels
with girth and cogirth Ω(N), partitionable into two bases. There are
n orders, each with n disjoint adjacent exchange pairs. For any fixed
collection of trees with total leaf count V, the mean number of these
pairs hit under a uniform choice of order is at most

    (2b/n + 2/b) V,     b any positive integer.

A hit is a direct receipt from the earlier to the later label in the
[simultaneous tree lemma](TREE_PRICES.md), or the reverse receipt in
the reversed dual. Each tree gets its own mask and marks, chosen
**after** seeing the order. Count both directions' tree volumes.
The bound permits arbitrary node sets, including flats. Thus bounded
load gives O(√N) hits on some order. Even covering half the pairs on
average requires Ω(N^(3/2)) volume. Linearity gives the same bound for
expected volume of random trees chosen independently of the order, or
fractional coverage capped at one per pair.

The result applies to full-node coverage and cooperative spanning
without preliminary comparisons. Indeed the later label becomes a
winner if the two adjacent labels are swapped. No subset of earlier
labels omitting its mate can span it. The mate must therefore be
received, and a strictly increasing path between adjacent labels must
be a single edge. The same argument works in the reversed dual.
For full nodes one can use the common mask of TREE_SPANS. This does
not bound arbitrary deductions from the comparisons used to produce
receipts, nor an algorithm that chooses new trees after comparisons.

## A switch with only linearly many labels

Think of two banks of n ports. A short prefix selects a cyclic shift
in each of d coordinates. Contracting this prefix makes precisely the
matched ports parallel. The trick is to implement translations by
independent diagonal operations in Fourier coordinates.

Index both banks by G = (Z/3)^d. Work in two copies of F₄^G, viewed
as **binary** vector spaces. Write w²+w+1=0, and Fᵢ[a]=w^(a·i).
The Fᵢ are independent over F₄ since pairing with F₋ⱼ gives zero
off the diagonal by the geometric sum and n = 1 in the field on it.

* Use one binary column per port Lᵢ=(Fᵢ,0), Rᵢ=(0,Fᵢ).
* For each a in G and p in Z/3, supply two binary
  columns (eₐ,w^p eₐ) and w times that vector.

There are 8n labels of binary rank 4n since phases zero and one
together span both banks. For shift s put the two columns at phase
a·s first for each a, all 2n before any ports. Their span is the
kernel of

    (u,v) ↦ v + diag(w^(a·s)) u.

In the quotient Lᵢ and Rᵢ₊ₛ both map to Fᵢ₊ₛ. Process these pairs
consecutively in any order, either orientation, then all unused
switches in public label order. Each pair contributes exactly one winner. Swapping it
exchanges just those two memberships. Across the n shifts no unordered
port pair occurs twice. No randomisation of pair order is needed.

## Binary padding

Write the core in basis coordinates [I | A], A square of side 4n.
Add k = 16n rows and columns to A, filling every new position with
an independent fair bit, and use the enlarged identity. Put the new
identity labels first and new nonidentity labels last. Contracting
the former and deleting the latter returns the core exactly.

For any nonzero combination of ≤ δN rows of the enlarged nonidentity
matrix, its entries in the k new columns are independent fair bits.
The probability that at most δN of them are nonzero is at most
2^(−k) times the number of subsets of [N] of size ≤ δN. Union bound
over at most that many combinations, and repeat for the transpose.
For δ = 1/100 this tends to zero since twice the binary entropy of δ
is less than k/N. This excludes small cocircuits (row space) and
circuits (null space), respectively.

The top 4n rows have full rank with probability 1−o(1) using just
the k new columns. Conditional on this, the k fresh rows complete
a basis with probability ∏_{j=1}^k (1−2^(−j)) ≥ 1/4. Thus one
completion gives both distances and two bases. Fix it for all shifts.

## Why a tree has so little capacity

Refine a tree to binary, leaving inserted nodes unmarked. A receipt
x → y means x lies in the mask W and inside the first marked ancestor
S of y, and every masked leaf of S precedes y.

**One per direction per cut.** Fix a subtree A. If x is inside and
y outside, S contains A. So x must be the last masked leaf of A,
by adjacency. If y is inside and x outside, all such y have the same
first mark above A. Only the last masked leaf of that mark can be
their adjacent predecessor. This proves at most two hits across each
edge per order, even though the mask and marks can vary across orders.

**Count all orders at once.** Process the binary tree bottom up.
Each child passes fewer than b residual leaves. Whenever the combined
size reaches b, close this group and pass zero. Do the same at a leaf
if b = 1. There are at most m/b closures for m leaves. Each cut at
a closed subtree accounts for at most 2n distinct hits over all
orders. Any pair in different groups crosses at least one such cut,
including pairs involving the final residual group. Within a group
of size h ≤ 2b there are at most h² distinct ordered pairs, each
used in at most one order. Summing gives 2nm/b + 2bm. Divide by n
and add over trees. Reversing the dual changes neither the adjacency
nor the disjointness across orders.

## What preparation buys

Under the promise above, compare the primary column of phase zero
against phases one and two at each coordinate unit vector a. The
earliest phase is s at that coordinate. At most 2d comparisons reveal
the matching. A forest of n two-leaf trees can now receive every
mate, and comparing the n pairs settles the ports. The ports supply only
n binary dimensions after the switches. Scan the unused switches in
their public order to complete the core for free. The padding columns
then lose. Arbitrary orientations of the n pairs allow 2^n different
answers per shift.

More generally, an adaptive choice among T fixed forests of volume
at most V can hit at most T times the displayed mean bound, by taking
their union. Thus with V = O(N), Ω(log N) binary preparation answers
are necessary to choose a forest hitting a constant fraction on
average. This counts hits by the chosen forest alone. The coordinate
tests attain this scale. The obstruction is to committing too early.

## Verification

[FourierSwitch.lean](../../LinearMatroid/FourierSwitch.lean) proves the
oriented bottleneck and the tree packing and capacity bounds given
a cut budget and distinct hits. The Fourier construction, padding,
application to the two orientations and averaging are written proofs.
[The finite check](../../experiments/fourier_switch.py) tests the quotient
by binary elimination for d = 1, 2, 3 without padding.
