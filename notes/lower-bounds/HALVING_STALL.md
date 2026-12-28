# A long pause in halving over bases

Claude's question on wild-labels (0076c5f) asks whether one can
always compare two keys so that either outcome refutes a constant
fraction of the remaining bases or settles a label. Refutation means
that the comparisons imply a cheaper feasible one-element exchange.
A settled label has the same membership in every remaining basis.

**Even for selecting the cheapest half, there are linear-length
histories from which every strategy can be forced to spend an
unbounded number of further comparisons while settling no label
and refuting a vanishing fraction of the candidates in total.**
Every candidate counted here is achievable by an actual order.

This concerns arbitrary histories. It leaves open both amortisation
and the possibility of avoiding these states by a good policy.
The [symmetric exchange tournament](../prediction/RARE_SCALE.md) still gives
progress of at least one candidate whenever two remain.

## The history

Take d ≥ 9, m = 2^d − 1. Use U(m²,2m²). Split the labels into
two equal halves H and L. Our adversary will put all H before all L.
Each half has m blocks of m labels indexed by the nonzero binary
vectors of dimension d. Each block has a distinguished leader.
Make the following comparisons.

* In each H block put every other member before its leader.
* In each L block put its leader before every other member.
* Put the H leader of u before the L leader of v if u·v = 1
  over the two-element field.

This costs 2m(m−1) + m·2^(d−1) comparisons. There are no other
constraints except their transitive consequences. In particular
every label of H block u precedes every label of L block v for
u·v = 1. The leaders let us impose these dense constraints cheaply.

The unrefuted bases are exactly the downward closed sets of size
m². Indeed all exchanges are allowed, and any such set can be
placed first by sorting it and its complement separately in orders
consistent with the comparisons.

## Very few candidates touch a specified block

Think of an alternative to H as dropping s labels of H and adding
s labels of L. Let A and B be the sets of blocks with drops and
additions, respectively. Every vector in A is orthogonal to every
vector in B. If their spans have dimensions a and b then a+b ≤ d.
Consequently |A|·|B| ≤ 2^d. This alone does **not** bound the
larger support by the square root. We also use equal block sizes
and the number of ways to fill them.

Use the uniform distribution over all initial candidates. Those
with s ≤ m^(5/4) number at most

    (1 + floor(m^(5/4))) · (m²)^(2 floor(m^(5/4))).

In contrast, choose two orthogonal coordinate subspaces of dimension
floor(d/2), one in each half. Pair their nonzero vectors arbitrarily.
In each paired block drop the H leader and add the L leader. Match
the other m−1 positions and independently choose whether to swap
the membership of each matched pair. All choices give ideals, so
there are at least

    2^((m−1)(2^floor(d/2)−1))

candidates. Thus small s has probability exp(−Ω(m^(3/2))).
Otherwise each support has size at least s/m > m^(1/4), so each
has size at most (m+1)/m^(1/4). The action u ↦ Tu, v ↦ T^(−transpose)v
for invertible T permutes the histories' constraints transitively
on blocks within each half. Hence the probability that a given
block is touched is O(m^(−1/4)).

## The adversary

Fix any total order with H before L, nonleaders before leaders
within H and leaders before nonleaders within L. Answer every
further question accordingly. Consider any t ≤ floor(d/2) questions.

Every initial candidate that agrees with H throughout the at most
2t endpoint blocks still works. Its members come before its
nonmembers on every new comparison, whenever membership differs.
This property passes to transitive closure. By a union bound at
most O(t m^(−1/4)) of all initial candidates have been eliminated.
The argument applies to the actual path of any adaptive strategy.

For each individual H label x we can still drop it. Drop its
upward closure within H. This involves at most 2(t+1) labels
in at most t+1 blocks. Indeed at most t further H labels can be
reached as heads of new edges, and the old within-H edges can
only add the leader of an already reached block. All these block
vectors have at least 2^(d−t−1)−1 nonzero common orthogonal vectors.
Choose one such L block untouched by the new questions. At most
2t blocks are forbidden this way, and 2^(d−t−1)−1 > 2t for all
d ≥ 9. Add the same number of labels in that block,
leader first. This respects all old and new comparisons. No old
cross edge joins a drop to an addition, and no new one touches the
addition block. The two within-half closure conditions suffice for
all paths. The reverse construction adds any specified L label
using its downward closure and drops in an untouched H block.

H itself remains feasible. Thus no label has settled, even if
settlement is defined by all genuine completions. The length of
the pause is Ω(log n) on n = 2m² labels.

## Why a repair strategy would be happy here

On every feasible order min(|A|,|B|) ≤ √(m+1), so s ≤ m√(m+1).
The fixed guess H is within O(n^(3/4)) membership errors of every
candidate. [Prediction repair](../repair/REPAIR_FRONTIER.md) therefore
finishes in expected O(n) comparisons. A potential based on
candidate count alone overlooks this useful concentration.

A concrete question for the general problem is whether a state
with no good comparison admits either a low-error prediction or a
decomposition into smaller problems admitting such predictions.

## A longer pause starting from scratch

If we relax the requirement of two disjoint bases, even the empty
history suffices. On halves H,L of size m take all sets of size
at most m with at most k members from L, for k = floor(m^(1/3)).
This is a truncation of a partition matroid. The rank of a set
with a members of L and b of H is min(m, min(k,a)+b).
In fact its connectivity across any cut S is at least
min(k, |S|, 2m−|S|). If one side has rank m use the rank of the
other side. Otherwise the connectivity is min(k,a)+min(k,m−a)
where a counts L on one side. This is at least k.

Again use any order with H cheaper than L. For any t < k comparisons
and sufficiently large m, every label remains undecided. To drop a
given H label, drop its upward closure within H, of size at most
t+1 ≤ k. Add the same number of untouched L labels. This is a
feasible basis and a downset, so some completion has it as its
first m labels. Reverse the construction to add any L label.

Among all bases, at least a 1−2tk/m fraction avoid dropping or
adding any queried label by symmetry and the union bound. To ensure
these are genuinely achievable, take bases with exactly k additions.
These comprise a 1−O((k/m)²) fraction, since successive counts
binom(m,s)² for s decreasing from k decay at least geometrically
with ratio (k/(m−k+1))². Place the untouched k added L labels first
and the untouched k dropped H labels last. Between them use the
adversary order. Greedy takes the additions and all remaining H.
Thus even among actual possible answers only o(1) of the initial
family disappears over Ω(n^(1/3)) questions.

[Counting distant pairs](../prediction/FAR_HALVING.md) avoids this particular
obstruction and gives a positive result on uniform matroids.
