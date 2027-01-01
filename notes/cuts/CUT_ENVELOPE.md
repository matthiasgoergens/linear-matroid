# A single block model for many weight orders

[Overlapping envelopes](ENVELOPE_COVER.md) allow different synthetic orders for different groups of blocks.

Suppose we have learnt just some comparisons. Can we compile a direct
sum of small matroids *now*, before knowing the orders inside its
blocks? Here is a constant-factor answer for one-sided information.
It extends [one cut predicts every release](RELEASE_CONTEXT.md), where
the construction used a solve on the actual order.

Fix a matroid M, reference basis B (rows), outsiders X, a partition
into blocks, and any synthetic cheap-first order σ. Impose only these
promises on the real order π.

* If a row precedes an outsider in σ and they belong to **different**
  blocks, the row precedes that outsider in π.

In particular σ itself is admissible. Within a block no comparison
is prescribed. Think of σ as moving outsiders as early as we dare.
For a union R of blocks let kσ(R) count the outsiders winning when
we release just rows in R and outsiders outside R, contracting the
other rows and deleting the other outsiders, using σ. Put K equal
to its fair block-colouring mean.

**Theorem.** We can construct, without further weight comparisons,
a single direct sum D on the given blocks with basis B, and an
integer certificate L satisfying

    K ≤ max_R kσ(R) ≤ optimum worst loss ≤ L ≤ 8K.

Worst loss maximises over all admissible π and all releases S of
arbitrary labels. Loss counts winners of D missing from M, using
the same π and the same frozen decisions from B in both matroids.
The optimum minimises this worst loss over such direct sums.

Moreover on **any** π the same D has loss at most L + s, where s
is the minimum number of labels covering all broken promises. We
need neither their identities nor s. We can choose the partition,
B and σ by structural search after the information is acquired.
This gives a comparison bound only. Searching all cuts may be costly.

## Why the same model works

In any fixed minor with competitors split into rows and outsiders,
moving outsiders earlier across rows only increases the number of
winning outsiders weakly. Sort by adjacent swaps. Exchanging two
of the same kind keeps the count by the rank difference over the
pair. Promoting an outsider over a row preserves it if it won before,
and later greedy tests see the same predecessor set. To go from π
to σ on a cross-only test, bubble the next desired label into place.
No outsider must move later across a row, since that would violate
a promise. The same reasoning works in the reversed dual, exchanging
roles and reversing both orders.

Here are the details of the compilation. For each cut R,T take the
lifted answer F on σ, write F = B_T ∪ C ∪ Z with C ⊆ B_R, Z ⊆ X_T.
For i in T contract F minus Bᵢ and restrict to Bᵢ ∪ (Xᵢ minus Z),
restoring removed local outsiders as loops. For i in R do the same
in the reversed dual using the complementary answer and dualise back.
Let zᵢ(π) count external outsider winners against Bᵢ in that projection
when we replace local outsiders by X_T minus (Xᵢ ∪ Z). On R use
the reversed dual definition. Evaluate with **fixed F** throughout.

By the [release context proof](RELEASE_CONTEXT.md#a-bound-independent-of-s)
the following bill bounds loss for every release on π:

    2|Z| + kπ(R) + kπ(T) + Σᵢ zᵢ(π).                           (1)

The distinction between σ and π matters here. In that proof, comparing
the two isolated sides to the true solution costs kπ(R)+kπ(T).
Relaxing the contractions from B_R to C adds |Z| seats, and the
dual operation adds another |Z|. Surviving local predictions still
win in the enlarged side because the local projection forced every
one of its absent competitors other than the tested external labels.
These steps need only that F is a basis of the displayed form.
Optimality of F is used in the *averaging* argument below, on σ alone.

Every order-dependent count in (1) compares rows to outsiders from
different blocks. Thus each is at most its value on σ. Minimise the
synthetic bill over cuts and set L to that minimum. By the
[single-block toggle](../prediction/CROSS_CONTEXT.md#move-one-block-across-the-cut)
on σ the expected total z on each side is at most 2K. The other
terms average 4K. This proves the upper bound. For the lower bound
use σ itself and any cross-only release. Every direct sum with basis
B returns precisely the free rows. The [matching identity](../layouts/RELEASE_HALL.md)
also identifies this lower bound with worst pairing deficiency on σ.

## Handling broken promises once

Move exceptional rows to the very front and exceptional outsiders
to the very back, preserving the other labels' relative order. This
fixes all promises because they always point from rows to outsiders.

Moving one label earlier increases the loss between two greedy answers
by at most one. Each answer either stays fixed or gains that label and
loses one other. This follows from closure for the intervening labels
and equality of final ranks. If both change, the newly shared label
offsets one of the two possible losses of common winners. The reverse
move has the same bound by symmetry of the absolute change. Frozen
labels can simply be ignored. Undo the moves one by one. This proves
the additive s even if a single wrong label occurs in many projections.

## Using selection and partial comparisons

* Select the cheapest r labels at rank r. Place them first in σ,
  within each band putting outsiders first. All required comparisons
  are certified. For a uniform matroid choose the cheap set as B.
  Then K = 0 even with singleton blocks. For a general matroid one
  can extend a basis of the cheap restriction to B. Each cross test
  then splits at the threshold into tests in the cheap restriction
  and its complementary contraction. Indeed all forced dear rows
  are independent modulo the entire cheap set, and the available
  cheap rows together with frozen cheap rows span that set.
* More generally obtain upper price bounds for rows and lower bounds
  for outsiders from sorted anchors. Use those endpoints as σ, breaking
  ties outsiders first, using positive and negative infinity respectively
  when bounds are absent. One comparison per label to a proposed
  anchor suffices to get a valid endpoint, possibly infinite. The
  cost of preparing the anchors and choosing proposals is extra.
  For a fixed σ the promises can also be verified in expected linear
  comparisons by comparing each outsider with the maximum required
  row via batched set extrema.
* Solve the blocks of D on π. The full prediction has at most
  2(L+s) wrong bits. With bounded blocks, [single-mask repair](../repair/ROOT_REPAIR.md)
  now gives expected O(n + P(n)(L+s)) comparisons beyond preparation,
  where H = 1 + log* n and P = H log₂³(2H). This also works with
  any block solver of linear aggregate cost.

The guarantee can hold even if B itself misses half the labels.
Take q pairs (bᵢ,xᵢ) with identity rows and binary outsider matrix
A = I + J where J is all ones, q even. Put all outsiders first in σ.
There are no promises. Every nontrivial block cut of whole pairs
has cross matrix all ones of rank one. Hence L ≤ 8 simultaneously
for **every** order. Yet A is invertible since J² = 0, so on σ the
optimum contains all q outsiders. The dense graph of improving
off-block pairs has a perfect matching for q ≥ 2.

A general comparison transcript may admit no single σ capturing
all useful information. For instance, require bᵢ before xⱼ for every
i ≠ j with singleton blocks. At most one xᵢ can precede its bᵢ.
In a direct sum of parallel pairs the rows therefore miss at most
one winner on every release. Yet for an envelope to include every
allowed order it must put every xᵢ before bᵢ, so its maximum cut
cost is q. Allowing exceptions resolves this example. Put all rows
first, giving L = 0, and use s ≤ 1 for every allowed order. In general
one can minimise L plus worst s over orders extending the transcript
by free enumeration. We do not know whether linear comparisons
always make this quantity small enough with cheap block solves.

[Lean](../../LinearMatroid/CutEnvelope.lean) verifies the monotonicity
under sequences of adjacent swaps with fixed contractions. The model
and robustness arguments are written proofs. The
[check](../../scripts/check_cut_envelope.py) fixes each synthetic model
before varying real orders and exhaustively checks the additive cover
bound on all releases of the sampled instances.
