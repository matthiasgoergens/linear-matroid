# Random pairing can beat every fixed batch by a square root

[Sharing a seed across groups](BATCH_SEEDS.md) gives the sharp
tradeoff Θ(n + p² + np/t) for prediction with p clone groups and
at most t possible batches. The upper bound extends to hidden
classes of ordered exchanges.

Suppose there are p known groups of interchangeable labels. Inside a
group any permutation preserves the matroid. The weights can still be
arbitrary and distinct. Ask for a rank-sized prediction missing at most
n/96 members of the minimum basis, in expectation on **each** input.
All comparisons must be chosen before seeing any outcomes.

| One batch | Worst-case number of comparisons |
| --- | ---: |
| Fixed comparison graph | Θ(np) |
| Random comparison graph | Θ(n + p²) |

The upper bounds hold for any group sizes. The lower bounds already
hold on real-representable matroids with p = 4r groups of size b,
for every power of two r and every positive integer b, n = 4rb.
They allow random decoding, and the random bound allows expected
cost. For b = r this gives **linear versus n to the power 3/2**.
The constants work for any fixed positive error fraction at most 1/96,
with upper-bound constants depending on that fraction.

These are bounds for prediction. [Fresh repair](../repair/PREDICT.md) needs
predictions on recursive minors to give an exact solver. In particular
the one-round lower bound says nothing against linear adaptive
optimisation here, already available for large groups by
[packet shifting](../packets/PACKET_SHIFT.md).

## One random batch

This part needs only the packet property. In every possible order the
winners of each group form a prefix within that group. For clones,
swapping a dear winner for a cheaper loser proves it. Even an existing
partial comparison order R is fine if the property holds on every
extension.

Choose s = 96 independent uniform draws with replacement per group.
Compare all these anchors against one another, and each anchor against
every label of its own group. This uses at most (sp)²/2 + sn comparisons.

Give each anchor its own time. Give each other label the timestamp
just after the previous anchor of its own group, or bottom if none.
Raise each timestamp to the maximum over its closed R-downset and
break ties by a fixed extension of R. All of this is known. Return greedy in this proxy
order, including the actual identities of its winners.

Fix the true order. Every final timestamp is no later than its own
label in true time. In a group of size m let x be the first true
loser, if any. An anchor z cannot become a false winner since
its true predecessors still precede it and rank has diminishing returns.
A nonanchor z at or after x cannot win in the proxy if there is an
anchor from x through z. Indeed the entire true prefix through
x then precedes z in the proxy. Splice that true prefix to the front
of the proxy. This is still an extension, with z's predecessor set
unchanged. A win at z would imply a win at x by the packet property,
contradicting x's original greedy test.

Thus the expected number of false winners in this group is at most

    Σ_{j=1}^m (1−j/m)^s ≤ m ∫₀¹ (1−u)^s du = m/(s+1).

Sum over groups. False winners equal missed winners because the two
bases have the same size. The sample size is independent of p.

## One fixed batch

Split large groups into pieces of size at most B = ⌈n/p⌉. There are
at most 2p pieces. For every pair of pieces, including a piece with
itself, choose O(B) comparisons hitting every rectangle A × D of
disjoint subsets of the respective pieces of size h = ⌈B/768⌉ each.
Such a graph exists. Each uniform independent pair of endpoints hits
a fixed rectangle with probability at least 1/768² and there are at
most 4ᴮ choices. Take a sufficiently large constant times B trials
and use the union bound. Find a successful graph by free search.
The total is O(p²B) = O(np).

Let P be the true order, Q any consistent order. In every piece mark
the last h−1 true winners in Q and the first h−1 true losers in Q,
or all if fewer. Every reversed feasible exchange at G(P) touches
a mark. Indeed let x be an unmarked winner exchangeable with an
unmarked loser y preceding it in Q. There are h true winners at or
after x in its piece and h true losers at or before y in its piece.
Every one of these winners can exchange with every one of these
losers, by permutations preserving G(P). Hence the whole rectangle
is ordered one way in P and the other way in Q, impossible.

The [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
charges each missed winner to a distinct mark. There are at most
4p(h−1) ≤ n/96 marks since pB ≤ 2n. Return G(Q).

## How to hide a pairing of groups

Here is a smaller real version of the [binary translation](../adaptive-tests/SHIFT_PAIRS.md).
Index r coordinates by bit strings of length log₂ r. Use two copies
of real r-space. The 2r targets Lᵢ,Rᵢ are their coordinate vectors.
Put uₛ(i) = (−1)^(s·i) and include 2r selectors

    (uₛ, +uₛ), (uₛ, −uₛ).

The uₛ are an orthogonal basis by cancellation in a differing bit.
For shift d take one selector per s with sign (−1)^(s·d). They span
the graph of the permutation i ↦ i XOR d, since translation acts by
these signs on the basis vectors. Contracting them leaves r independent
parallel pairs Lᵢ,R_{i XOR d} (opposite vectors in the quotient).

Replace **every** vector v by b columns forming a generic basis of
the b-dimensional space v ⊗ ℝᵇ. All columns in a group are clones.
Indeed use independent indeterminates for the coefficients of each
column and specialise to algebraically independent reals. Permuting
the variables preserves which minors vanish. The rank of any union
of whole groups is b times its former rank by tensoring the span.

Order the selected groups first, then the matched target blocks
consecutively in increasing i, and finally the remaining selectors.
All first groups win. After their contraction each paired block is
U(b,2b), independently of every other block. Its two groups span the
same b-space in the quotient, and any b columns there can be made a
basis by specialising them to distinct coordinate directions, so
genericity gives independence. The last groups all lose.

## Why a fixed graph pays b times as much per potential pair

Fix a graph of comparisons. For shift d and each paired block let hᵢ
be the number of distinct left labels queried against the right group
of that block. Within the block use two orders

    queried left, remaining left, right
    queried left, right, remaining left.

Keep each list in the same internal order. Every queried comparison
agrees, even across blocks. But the winners differ by b−hᵢ per block.
A common prediction has summed misses at least Σᵢ(b−hᵢ), also in
expectation over any decoding coins. Thus Σᵢ hᵢ ≥ rb−2n/96.
Each shift uses disjoint cross-group comparisons. Summing over all
r shifts costs Ω(r²b) = Ω(np).

## Why the random bound is sharp

For a uniform shift, independently flip a fair bit per block to put
either the left or the right group first. Condition on the chosen
batch, even revealing the shift to the decoder. An untouched block
with no internal cross-group comparison hides its bit completely.
For a batch of q comparisons the expected number of touched blocks
is at most q/r by uniqueness of the shift. Each untouched block
contributes b expected wrong membership bits, whatever the decoder
does. Total wrong bits equal twice the misses. Hence

    2n/96 ≥ b(r − E q/r),

giving Ω(p²). For Ω(n), fix one shift and independently shuffle
each block uniformly. In a block with u untouched labels (incident
to no comparisons), even revealing which touched labels win leaves
the other identities symmetric. If a of the u win, the expected
wrong bits there are at least min(a,u−a) ≥ b−(2b−u). Sum over
blocks to get 2n/96 ≥ rb−2 E q. Both priors are supported on legal
strict orders and are independent of the algorithm's coins.

For arbitrary 5 ≤ p ≤ n choose the largest power of two r ≤ (p−1)/4
and b = ⌊n/(4r)⌋. The hard core has at least n/2 labels and r = Θ(p).
Pad with loops and split groups to reach exactly p groups. The same
inequalities hold with 2n/96 ≤ rb/6. For p ≤ 4 use uniform selection
of half the labels, partitioned arbitrarily. The untouched-label
argument costs Ω(n) for n ≥ 2.

## What this says about finding rivals

With b = r, a random batch can afford just a constant number of
comparisons per possible pair of groups on average. The sample is
shared across all rival groups of a label. A fixed batch would need
to guard against the adversary putting every queried endpoint at
the front. In particular a proof seeking a fixed sparse comparison
graph for every successful random batch would lose a polynomial
factor even for prediction.

[Lean](../../LinearMatroid/CloneBatch.lean) checks the anchor splice using
the existing packet theorem, the reversed rectangle contradiction,
the two local indistinguishable orders and the arithmetic of scaling
a contraction. The probability bounds, construction, and global
comparison theorems above are written proofs.

[Finite checks](../../scripts/check_clone_batch.py) cover 38,880 proxy orders,
selector ranks through r = 8, and every cross-group query graph
through b = 4 for the indistinguishability argument.
