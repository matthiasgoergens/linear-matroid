# The maximum gain is a longest path on marked frontiers

[Disjoint adjacent swaps](SWAP_PIVOTS.md) give a smaller parameter for price search, with no additive batch error.

Fix a finite matroid and the known cheap-first comparisons P. An
independent batch gives each label an old and a weakly earlier new
position. Every mixture must be a strict linear extension of P.
D is the largest number of new greedy winners in a batch.

The [prefix rank test](FRONT_CUT.md) gives an **exact** description of
D. It also gives a factor-four estimate using only unmarked prefix
sets as states. Both are structural computations using no new weight
comparisons. Neither finds a linear comparison strategy on its own.

## The game

Start with an empty prefix I. Whenever labels first become available
(all their prerequisites are in I), mark any subset of the newcomers.
An available label keeps its status until processed. Let L be the
available, unprocessed labels and S the marked ones among them.

Choose any y in L. Score one precisely when

* y is unmarked,
* y increases the rank of I, and
* y does not increase the rank of I ∪ S.

Append y to I, forget its mark, and continue until all labels are
processed. **The maximum score equals D**, even with the starting
order fixed on both sides of the equality.

For the upper bound, collect all labels ever marked into A. Give
each marked label a new slot immediately after its last prerequisite
in the old order, or at the start if none. Use separate slots in
each gap, preserving the old order within ties. Leave unmarked
labels fixed. Every mixture is legal because each marked label
remains after even the old position of every prerequisite.
An unmarked y now sees exactly I ∪ S. Every point therefore loses
an old winner. The total number of losses equals the number of gains.

Conversely, given any batch gaining W, mark exactly W. Move only W
to their proposed new positions. Each still wins since it sees a
subset of its final predecessors. Stationary labels can only lose,
so exactly |W| old winners are displaced. Every mover crossing such
a winner y was available at y's old prefix, since that mover alone
could have advanced. Thus I ∪ S spans y, so every displacement scores.

The two inequalities also let us extract a worst batch from an
optimal play by moving the marked labels into the specified slots.

## Computing the maximum

The state is (I,S). The frontier L(I) is implicit. From this state
try each y in L, set J = I ∪ {y} and maximise over successor states

    (J, (S − {y}) ∪ T),     T ⊆ L(J) − L(I).

Add the score at the current step. At the empty prefix optimise
over all initial markings. Past marks never enter a future test.

There are N = Σ_I 2^|L(I)| states, at most 3^n, summing over ideals.
Even with the choice of T there are at most 2nN transitions.
For a fixed destination (J,S') and last label y, the previous prefix
is J − {y}. Marks on its surviving frontier are forced by S', and
only the previous mark of y is free. Thus we can replace a factorial
scan of [starting orders](../packets/UNSORTED_ANCHORS.md#the-exact-worst-batch-from-a-fixed-order)
by single-exponential structural work with a rank oracle. For width
w there are at most 2^w states per ideal.

For example, take four chains of length ℓ ≥ 3 and uniform rank 2ℓ.
The [cut example](FRONT_CUT.md#four-chains-where-the-distinction-matters)
gave D ≤ 8 for ℓ divisible by eight. Here **D = 3**. Scoring requires
at least 2ℓ − |I| marked competitors and at most three can coexist
with an unmarked next label. Only the last three winning steps can
score. Process 2ℓ − 3 labels from the first three chains leaving
at least one in each, then take three from the fourth. Mark the
three exposed heads of the first chains. All three steps score.

## A constant-factor estimate without persistent marks

For each winning step (I,y) let h(I,y) be the probability that a
fair independent subset of L(I) − {y}, together with I, spans y.
Give losing steps weight zero. Write Q for the maximum sum of h
along an ideal path. Then

    D/2 ≤ Q ≤ 2D.

Indeed, for a fixed starting order and batch gaining W, draw a fair
independent cut A. Move only W ∩ A. All |W ∩ A| displaced winners
pass the rank test, even when we ignore the requirement that they
be unmarked. The expected number passing is therefore at least
|W|/2. Conversely each test ignores its own bit, so half the expected
number passing actually score. Every marking scores at most D.
Both bounds hold separately at each starting order.

Both constants are sharp even for a fixed starting order. For disjoint
parallel pairs without comparisons, each pair contributes one to D
and 1/2 to Q. For the other extreme start with r independent binary
unit vectors followed by m parallel copies of their sum, again without
comparisons. At this start D is one. The i-th unit vector passes
exactly when some copy is marked and all r−i later units are marked.
The sum is 2(1−2^(-m))(1−2^(-r)), approaching two. This second
example concerns the fixed start only.

The unmarked path bound uses one nonnegative local weight per
transition. Learning more comparisons can only remove paths and
lower the weights on surviving paths by shrinking their frontiers.
In particular the [key flood target](../general/KEY_FLOOD.md) is equivalent up
to constants to making the longest such path cheap. This still
requires controlling **every** surviving path, even if the actual
input follows a cheap one.

## Verification

[FrontCut.slots](../../LinearMatroid/FrontCut.lean) constructs the integer
positions and proves simultaneous legality for every subset.
[FrontExact.exactCap](../../LinearMatroid/FrontExact.lean) proves the
equivalence of the cap and the score bound for all orders and global
mark sets. The proofs of both directions preserve the starting order.
The DP, probability calculation and examples are written arguments.

Run `python3 scripts/check_front_exact.py` to compare the DP and its recovered
play with all starting orders and subsets of earliest moves on 100
seeded binary instances. It also runs the four-chain examples.
