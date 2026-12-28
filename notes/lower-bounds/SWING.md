# When short proofs fail, the remaining order can be cheap to describe

**Update.** [Random insertion](../prices/SWING_INSERT.md) gives exact expected
linear comparisons for every bounded switch size on one transcript.
The older prediction and special cases below give alternative methods.

[One test per outsider](../ideals/SLOT_TRANSFER.md) transfers local prefix
bounds across a sorted subset, allowing several long chains and
arbitrary cross comparisons.

[Long sorted chains](../ideals/SWING_CUT.md) of arbitrary lengths and number
admit exact expected linear comparisons at bounded switch size,
including a version with exceptional comparisons.

[Layered prefix repair](../ideals/SWING_LAYERS.md) gives an exact linear
comparison bound on a single transcript of bounded height and
bounded simultaneous switches.

[Random anchors](../prices/SWING_SAMPLE.md) handle one outsider per retained
anchor up to arbitrarily small additive error, even after adaptive
deletions from the sample.

[Local costs](SWING_COST.md) allow the ambiguous groups to depend on
the true order. A bound on a positive fraction suffices for the general
conjecture. For one-comparison certificates the
[local bound is exact](SWING_COST.md#exact-local-bound-for-one-comparison-certificates)
on a single instance and adapts to the actual order.

Let P be the transitive closure of m price comparisons on an arbitrary
n-label matroid. We minimise with strict keys. Call an antichain T
**switchable** if, with the other labels in one fixed compatible order,
we can insert T as a block in two places so that

* in the earlier slot every member wins, and
* in the later slot every member loses.

The internal order can be the same. In fact it does not matter. Put s
equal to the maximum size of such a set. All structural work is free.

**Prediction theorem.** For fixed k ≥ 1 and ε > 0, if s ≤ k we can
predict the whole greedy membership mask with at most εn wrong bits
in expectation, on each input, in

    O_{k,ε}(n log₂(2+m/n))

expected additional comparisons. No tree layout is required. For s ≤ 1
we can solve **exactly** in expected O(n) additional comparisons even
when m is unbounded. For larger fixed k the prediction result on one
transcript does not assert an exact linear bound on that promise alone.

**Sufficient condition for general optimisation.** On every minor,
spend expected linear comparisons to bound s by an absolute constant.
Then [fresh prediction and repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
give an exact Las Vegas linear comparison algorithm. It suffices even
to exempt a subset Z of expected size at most n/32 and bound s on the
remaining labels. Keep the whole matroid and transcript when testing
sets disjoint from Z. The exemption can depend on the actual order
without being supplied to the predictor. We do not know how to make
such preparations in general.

## The two contexts

Write A for all strict predecessors of members of T and C for the
complement of T and its strict successors. Then A ⊆ C, and T can be
put just after either, keeping the exterior order fixed by listing A,
then C minus A, then the rest. By diminishing returns the test is

    r(A ∪ T) − r(A) = |T|,      r(C ∪ T) − r(C) = 0.           (1)

Indeed every earlier insertion context must include A, and every
later one lies inside C. Thus (1) is necessary and sufficient. The
property is hereditary on T, since shrinking T can only reduce A
and enlarge C.

Taking ideals A ∪ T and C shows s is at most the [pair defect](../ideals/IDEAL_POLAR.md)
max r(I)+r(J)−r(I∩J)−r(I∪J). It can be far smaller. Two chains
of length h on a rank-h uniform matroid have pair defect h but s ≤ 2.
It is also at most the [independent batch gain](../packets/UNSORTED_ANCHORS.md):
move any subset of T from the late to the early slot. On disjoint
parallel pairs with consecutive pairs ordered but the two members
incomparable, s = 1 while one independent batch can gain one winner
per pair. These examples compare parameters, not problem difficulty.

## An exact rank formula

For any designated V, the largest switchable subset of V has size

    max   r(I) + r(J) − r(I ∩ J) − r(I ∪ J)
    over ideals I,J with I minus J an antichain contained in V.

Only one side of the difference has to be an antichain. The other
side may even lie entirely outside V. One direction follows from (1)
with I = A ∪ T and J = C.

Conversely, put T = I minus J. Run greedy twice on T in the same
order, starting once over I ∩ J and once over J. By diminishing
returns every second-scan winner also won the first scan. Keep just
the first-scan winners lost on the second scan, calling this set W.
Telescoping ranks gives exactly the displayed defect for |W|.

Now W is independent over I ∩ J, since we can omit all other labels
of T in the first scan. In the second scan put all of T minus W
first. The members of W still lose by diminishing returns. Every
predecessor of W is in I ∩ J by the ideal and antichain conditions.
And J together with T minus W contains no successor of W. Thus the
two scans give (1) for W.

## Prefix shattering forces a simultaneous switch

A label is **hard on an order** if no set of at most k additional true
comparisons fixes its membership among all extensions of P. Neither
the set H of hard labels nor its order is given.

Consider all possible lists of hard labels in increasing price order.
We also allow dropping arbitrary labels from these lists. Fix one
possible support U and take all prefixes of all such lists on U.
This is a family of subsets of U.

**Key lemma.** If these prefixes shatter a set T of k+1 labels, T
is switchable. Shattering means that every subset of T occurs as
the intersection with some prefix. Only singletons and complements
of singletons are needed.

Indeed each x in T can occur first among T in a list, and also last.
Thus T is an antichain. In the last case the k comparisons putting
x last cannot settle x. In particular some compatible order with x
last among T makes x win. The cheaper prefix before x in that order
contains A and the other members of T. By diminishing returns x raises
rank even over A ∪ (T minus x). This works separately for each x, so
all of T is independent over A.

Likewise when x is first, the comparisons putting it first do not settle
it. Some compatible order has x first among T and losing. Its cheaper
prefix lies inside C. Thus C spans x. This proves (1). The witnessing
orders may differ for every label and orientation.

## Count the possible orders, without finding the hard labels

If s ≤ k, the prefix family has VC dimension at most k. On any t
remaining labels its traces therefore number at most

    Σ_{i=0}^k binom(t,i) ≤ (t+1)^k.

For completeness, split a set family according to the last coordinate
and erase that coordinate. The union of the two trace families has
dimension at most k. Their intersection has dimension at most k−1,
since a shattered set there can add the erased coordinate. The two
sizes sum to the original size, giving the binomial bound by induction,
with dimension zero allowing one set. The polynomial estimate encodes
a subset by at most k sorted indices padded with zeros.

Recursively bisect each hidden list in order. At a node with a known
support of t labels, the first half is a trace of a prefix, hence costs
at most 1+k log₂(t+1) bits to specify. This works inside any node by
intersecting a full prefix with its support. The sum is O(kn) bits:
in a balanced bisection tree the nodes with size in (2^j,2^(j+1)]
have disjoint supports and cost O(k(j+1)n/2^j) altogether. Spend n
more bits to name U. Thus there is a public menu of exp(O(kn)) lists
including the true sorted H. Construct it by exhaustive enumeration.
With exemptions keep only lists on supports containing no switchable
(k+1)-set. The same argument includes the true sorted H minus Z.

## How to use the menu

1. Run [path halving](PATH_HALVING.md) with error allowance ηn.
   Its [weighted skip proof](CHAIN_CLAIMS.md#dropping-the-promise)
   gives the property needed here: **outside H**, at most ηn predictions
   are wrong. Every passed trial on a nonblank is right, and at most
   ηn nonblanks are skipped. This is stronger than a total h+ηn error
   estimate. Use the original P to define H throughout.
2. Run [hidden subsequence recovery](HIDDEN_CHAIN.md) on the public menu.
   In expected O_{k,η}(n) comparisons it supplies a certified sorted
   chain L missing at most ηn of H minus Z in expectation.
3. Outside L force the prediction, contracting proposed winners and
   deleting proposed losers. Solve on L in its known order. With e
   outside mistakes there are at most e further mistakes inside L.
   To see this, swap each incorrect fixing to its true status one at
   a time. The deletion and contraction answers on the remaining
   labels are nested by diminishing returns and differ by at most
   one in size. With all fixings correct the answer is the true
   restriction.

The expected Hamming error is at most 4ηn + 2 E|Z|. Use η = ε/4
without exemptions, or η = 1/256 for the sufficient condition since
1/16 + 1/64 < 3−2√2. The comparison cost follows from step 1.
For random preparation use log₂(2+m/n) ≤ 1+m/n.

The same proof permits a partition of the nonexempt hard labels
into a fixed number of classes, each containing no switchable
(k+1)-set, even if the partition is hidden. Name the colour of
each label, describe the individual lists and then the sequence of
colours to interleave them. This still takes O(n) bits.

## Exact when no pair can switch

Run the [single-comparison filter](REDIRECT.md) in both orientations,
including already settled labels. It finds all labels with actual
certificates of length at most one and their correct bits. The rest
are exactly H for k = 1. Any two remaining labels have only one
possible relative order among extensions keeping them both hard:
otherwise the two singleton traces shatter the pair. Enumerate such
extensions without comparisons. The remaining order is therefore
known, and fixing the settled labels and scanning this order finishes
exactly. This argument needs no bound on the original transcript size.

## Verification scope

[Lean](../../LinearMatroid/Swing.lean) proves that the extremal comparison
witnesses force the antichain, the two contexts and the rank equalities.
[SwingDefect](../../LinearMatroid/SwingDefect.lean) proves both directions
of the exact rank formula by extracting a sublist of the specified
size and constructing ideals from (1).
The coding argument, probabilistic algorithms and their composition
are written proofs.

[The finite check](../../scripts/check_swing.py) enumerates compatible permutations
on 160 small uniform and binary instances. It computes switches directly
by holding the exterior order fixed and comparing insertion slots, then
checks the formula for every designated subset. For k = 1,2 it computes
hardness by star comparisons, checks the shattered sets against the
[clique count](SWING_COST.md), and tests order uniqueness for k = 1
when no pair switches. It does not simulate the probabilistic recovery.
