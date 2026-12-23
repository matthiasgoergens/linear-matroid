# Sampling across bin boundaries

Matthias Görgens's bin normal form leads to a variant of the
[block algorithm](README.md). The Python implementation still uses separate
D and F groups. Here we sample a whole bin at once.

## Normal form without comparisons

Write a bin as (x,k), with growth g = x−k. Insert x items and delete
the minimum k times. Equivalently use G^g R^k in any order of the keys.
Indeed after the G operations each R retains the largest |Q|+g items
seen so far, counting the incoming queue Q. Thus only the set of arrivals
matters. Reversal and bit complementation give G^k R^g in reverse bin
order, precisely the proposed dual rule.

After canonicalisation, strip leading R operations (certain losses)
and trailing G operations (certain wins). The remaining word splits
uniquely into maximal runs paired as G^+ R^+. These are strict bins.
For a full-rank instance, or an R-only prefix followed by a G-only
suffix, this decides everything even when the original rank is positive.

## One rounding rule

Sort a bin lightest first, with 1-based ranks. Keep exactly ranks
congruent to k modulo 4. Delete ceil(k/4) in the sampled bin.
Its growth is floor(g/4). Allow degenerate bins internally.

For a threshold t, let c count arriving keys at most t. Let s count the
sampled ones among them. Then

    s − ceil(k/4) = floor((c−k)/4).

The floor here is mathematical, including for negative differences.
For example with k=6 and x=15 keep ranks 2,6,10,14 and delete two.
If c=5 the net change before truncation rounds from −1 to −1.
If c=9 it rounds from +3 to 0.

Given incoming counts q ≥ 4p, the outgoing counts therefore satisfy

    max(0,q+c−k) ≥ 4 max(0,p+floor((c−k)/4)).

This is the largest integral net change compatible with that inequality
for every incoming q ≥ 4p. Take q=4p with p large to see necessity.

A surviving representative y witnesses a positive sampled count at
threshold y at every bin end from its own onwards. The full count stays
positive there too. Popping y or a heavier key from its bin would leave
zero such keys at that bin end or a later one, since all arrivals precede
the deletions. Hence lift through y in the entire bin.

## Why at most three misses per bin on average

Let z be the number of surviving samples from a bin and u its lifted
count. From the heavy end the samples start at position 1+(g mod 4)
and are spaced four apart. Thus

    u ≥ 4z − 3 + (g mod 4).

Even z=0 satisfies this. Sum over h bins. Since the total number of
surviving samples equals the total sampled growth, the residues cancel.

    sum u ≥ 4 sum floor(g/4) − 3h + sum (g mod 4) = r − 3h.

This is a global guarantee. An individual bin may lose more than three.
The sample length is at most (n+3h)/4. After dual orientation the two
recursive lengths sum to at most 3n/4 + 15h/4.

## Keeping the number and size of bins under control

Directly sorting a huge bin can be too costly. Many tiny bins can also
round all growth away. To handle both, use the exact block identity
from [section 2](README.md#2-exact-action-of-a-block-on-an-unknown-incoming-collection) of the original algorithm.
Each fixed-width block becomes R(D_i) followed by G(F_i).
Read across the cuts instead of within them.

    D_1 | F_1 D_2 | F_2 D_3 | ... | F_(b−1) D_b | F_b

Each interior pair is a bin with k = |D_(i+1)|. Its two parts may
be freely mixed before sampling. Keep the two endpoints as degenerate
bins for the count. Empty bins contribute nothing.

With width 64 and n>64, h ≤ ceil(n/64)+1 ≤ 3n/64. Each bin has at most
128 items. The combined recursive size is at most 237n/256, strictly
below n. Use exact simulation up to 64 and contract in the original
oriented word as before. This gives deterministic linear work.
The constants here demonstrate shrinkage, with no claim of optimality.

[ShyBins.lean](../LinearMatroid/ShyBins.lean) checks the sampled ranks,
size, threshold inequality and lift arithmetic. The normal form,
regrouping, global summation and algorithmic deductions above are written proofs.
