# Four guesses in a fixed priority order

**Update.** [Mask interpolation](MASK_INTERPOLATION.md) gives the additive
bound for any number of masks in fixed lexicographic priority over every
field, and a factor of two for arbitrary interleavings within a layer.

For four arbitrary subsets of a matroid representable over **any field**,
sort the labels stably by decreasing membership count and then by
decreasing lexicographic signature. Fix any priority on the four bits.
If G is the original greedy basis and H the reordered one, then

    |G − H| ≤ ∑ᵢ [r(Aᵢ) − |G ∩ Aᵢ|].

This is deterministic, including over finite fields. It also holds
on arbitrary matroids with singleton signatures. The coefficient one
is necessary even for two parallel labels with signatures 12 and 13,
if 13 comes first in the original order.

As in [mask layers](MASK_LAYERS.md), only comparisons within a single
signature are required, using a minor per signature. The representation
is used only in the proof. [Random priorities](MASK_REFINE.md) already
give a better *mean* coefficient on the saving for four masks. Here even
an adversarial priority works. Arbitrary permutations of the six
weight-two signatures can fail, as the complete graph on four vertices
shows in that note.

## The reduction

First move the count layers into order. This costs at most L misses.
In a layer with j ones the budget is s = ∑ r(Aᵢ) − j r(E), using
local ranks. The layer budgets sum to at most F − L, where F is
the right side of the theorem. These are the layer inequalities in
[mask refinement](MASK_REFINE.md#the-accounting-inside-layers).

The constant layers cost nothing. With one bit set, both answers in
each cell are subsets of the local restriction answer, so the union
has size at most ∑ r(Aᵢ). Subtracting the basis size proves the bound.
With three bits set reverse both orders, dualise and complement all
masks. This preserves the distance and budget and reduces to one bit.

In the two-bit layer contract common winners and delete common losers.
The two scans still return their respective residual bases. Indeed
a greedy answer remains optimal subject to fixings it already satisfies.
The budget cannot increase. Contracting a nonloop drops both incident
mask ranks by one and the total rank by one. Deleting a noncoloop
cannot raise any rank. Here all contractions and deletions are of
these types. Write d for the remaining rank. The two answers X and Y
are now disjoint bases covering the ground set, X for the original
scan and Y for the lexicographic scan.

## Extracting directions shared with earlier cells

Write the six cells in order as 12, 13, 14, 23, 24, 34.
The first cell contains only Y, since every X in it would still win
when promoted. The last contains only X, since a Y there could not
become a winner by moving later.

For each x in X, express its column as a linear combination of
preceding Y columns in the lexicographic scan. Subtract from x the
terms belonging to its own cell. The resulting vector lies both
in the span of its cell and in the span of strictly earlier cells.

**All d resulting vectors are independent.** Every subtracted Y
was earlier than x inside its cell, hence earlier in the original
scan too. There it lost, so it was already spanned by strictly
earlier X columns. In original X order the change of basis is
unit triangular. This is why simply assuming x itself lies in the
span of earlier cells would be unsafe.

Replace all X columns by these vectors. Every cell span is preserved
because the subtracted Y columns stay in the cell. Name the resulting
blocks as follows.

| Cell | Retained Y | Transformed X |
|---|---|---|
| 12 | A | |
| 13 | B | b |
| 14 | C | c |
| 23 | D | d |
| 24 | E | e |
| 34 | | f |

Here lowercase d in a block name denotes the block, distinct from
the rank d. For singleton cells no vector operation is needed.
Every rejected X already lies in the closure of strictly earlier
cells. The same applies whenever X precedes Y within each residual cell.

## The rank certificate

Read juxtaposition as union. Each lowercase block adds zero rank
to the preceding complete cells. Submodularity then gives

    r(AbBcC) + r(AdDeE) + r(bBdDf) + r(cCeEf)
        ≥ 2 r(AbBcCdDeEf) + r(bcdef).

The left side sums the four mask ranks. The right side is three
times the rank, paying for all d misses after subtracting twice the
rank. This finishes the proof.

For a short reproducible derivation, sum the eleven submodularity
inequalities on the following pairs, with input ranks positive
and union and intersection ranks negative.

    Abd       bBd
    Ab        Ad
    AbBc      AbBd
    AbcdDe    AbcdDf
    AbBcCdDe  AbcdDeE
    bd        cef
    AbcdDef   cCeEf
    AbBcd     bBdDf
    AbBcCd    AdD
    AbcdD     AdDeE
    AbBcdDf   AbcCdDeEf

Cancel the five zero prefix increments and use nonnegativity at
the empty set. [Lean](../../LinearMatroid/FourMasks.lean) checks the entire
rank certificate on ten blocks, using their table order with lowercase
first in each row. The change of basis and reduction are written proofs.
[The binary test](../../scripts/check_four_masks.py) checks the actual transformation.

The argument leaves open the fixed-priority question for four masks
on general matroids with repeated signatures. Submodularity alone
suffices **after** obtaining the shared directions. There is no
assumption here that such an extension always exists.
