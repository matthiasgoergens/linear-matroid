# Even choosing a few price prefixes requires adaptive comparisons

A layout fixed before seeing prices can be useless even if we sort
each bounded-size row exactly and get to choose the price cuts in
hindsight. In fact the [lattice lower bound](LATTICE_ROUNDS.md)
extends from predicting the answer to preparing for the much weaker
[common basis test](../prediction/OFFLINE_SURVIVAL.md).

## Result

Fix 0 < δ ≤ 1/2. Give the algorithm the binary matrix, two disjoint
bases, a prior and unlimited unweighted computation. On n labels,
after comparing actual weights in batches it may return a menu of
up to 2^(δn/256) bases. Count success if **one** listed basis lies
within δn/512 exchanges of **some** basis filling price prefixes
at δn distinct positive ranks. All choices after producing the
menu can use the full sorted input. The filled prefixes can be
different for each input.

For any fixed positive success probability, on a sequence of priors
the following bounds hold for expected comparisons.

* R fixed rounds require n^(1+1/(2·3^(R−1)−1)−o(1)) comparisons.
* O(n) comparisons require Ω(log log n) rounds, even in expectation.

The second family itself admits exact recovery in O(n) comparisons
and O(log log n) rounds on its support. It shows why we need to
choose **where** to compare adaptively. It gives no superlinear
lower bound with unrestricted adaptivity.

For the [shared cell test](../prediction/SHARED_CELLS.md), any
successful layout with W ≤ δn/512 gives such a basis after sorting
each row. For bounded row size this adds one nonadaptive linear batch.
The same obstruction applies to the actual slice defect, even if
one bypasses the score W, since the defect is the distance to the
face. In particular preselecting the layout from the unweighted
matroid and prior cannot suffice in general.

## Why the old pairs need changing

If the two labels of each hidden pair are consecutive, the all-row
basis can fill a prefix after every pair without learning a single
orientation. Instead use a leaf with b pairs, with b a sufficiently
large constant multiple of four. Modulo everything earlier they are
independent parallel pairs, represented by [I | I]. Flip independent
fair coins to choose one winner per pair. Put **all b winners first
in uniformly random order**, followed by the losers. These choices
are independent between leaves.

Let the preceding labels have rank s. At the first t positions of
the leaf the rank is s+t, for 1 ≤ t ≤ b. Any basis B filling this
prefix contains all t of those winners and exactly s earlier labels.
Hence it has at most b labels in the entire leaf, by the rank at exit.

Suppose a candidate A is within m exchanges of B. In each leaf trim
A to at most b labels by public IDs, giving a local set H. On leaves
where B fills a winner prefix, each trimmed label can be charged to
one local extra of A over B. Thus over all those leaves the number
of required winners missing from H is at most 2m. We do not assume
that A obeys the local quota before trimming.

## Conditional counting

Call a leaf clean if all its internal randomness is still fresh
after exposing the batches. Condition on the exposure including
the menu and the names of the pairs. Suppose at most δn/4 labels
are outside clean leaves. Assign each promised rank to a witnessing
prefix. Prefixes ending outside clean leaves account for at most
δn/4 ranks, and those ending among clean losers for at most n/(2b)
more. Choose b so that this is at most δn/4.

Let t in each clean leaf be the longest assigned winner prefix,
or zero. Then Σ t ≥ δn/2. For a fixed candidate and a fixed vector
of these lengths, inspect just the first min(t,b/4) winners in each
leaf. There are T ≥ δn/8 inspections. At each step after i pairs
in its leaf, the next winner is uniform among 2(b−i) labels, so
the chance of hitting H is at most 2/3. If M is the number missed,

    E[4^(−M)] ≤ (3/4)^T ≤ 2^(−T/4).

Indeed a hit multiplies the potential by one and a miss by 1/4.
Consequently Pr[M ≤ 2m] ≤ 2^(4m−δn/32). For m ≤ δn/512, union
bound over the menu and at most (b+1)^(n/(2b)) length vectors.
Choose b so log₂(b+1)/(2b) ≤ δ/256. Success then has conditional
probability at most 2^(−δn/64). No conditioning on the actual
witness or its selected lengths was used.

## Realising the leaves

Use the [two-dimensional lattice lift](LATTICE_ROUNDS.md#a-two-dimensional-lift-with-explicit-constants)
unchanged, starting with the b by b identity instead of [1]. At a
parent with child side size a use p = aL slopes and hⱼ = K(j+1)²
at height j. The lift isolates the exact child matrix after earlier
labels are contracted. It permits any order inside that child.
All priors are fixed before the comparisons.

Expose each clean parent's slope after the next batch is fixed.
Discard boundary labels and any child hit by an internal comparison,
revealing their contents. A comparison can be internal for at most
one slope and hits at most 2a labels. There are no previous internal
comparisons in a clean parent, so its slope is fresh. Cross-child
answers reveal nothing about child interiors. Thus after R rounds,
for Q total comparisons,

    E[number outside clean leaves] ≤ n Σⱼ 2/hⱼ + 2 E Q/L + padding.

Choose K sufficiently large and repeat independent roots to fit n
with o(n) padding as in the lattice proof. By Markov and the
conditional bound, success with any prescribed constant probability
requires Ω(nL) expected comparisons. The side sizes obey
a₀ = b, aⱼ = 48 hⱼ² aⱼ₋₁⁵ L³. For any proposed linear budget take
L sufficiently large and constant. At R = floor((log₅ log n)/2)
the root still has size o(n). An expected-round algorithm can be
cut off after R rounds, losing at most E[rounds]/R in success.

### Keeping the fixed-round exponent

The first lift needs extra care. Using the field lift at every
level would lose the near-quadratic one-batch bound. Instead take
the [height-one translation](LATTICE_ROUNDS.md#one-round-by-translation)
with p = bL directions. Within each equal-score fibre of matched
rows, group the translated pairs uniformly at random into batches
of b pairs, ignoring leftovers for the count. Distinct pairs of the
same score have no off-diagonal support between them, since every
other supporting row has strictly larger score. Thus each batch
really has matrix [I | I]. Leave leftovers as ordinary consecutive
pairs at that score.

Discard from the clean count fibres smaller than p b and any
incomplete batch. They cost o(1) of the labels. Indeed for dimension
d = ceil(√log₂ p), q = ceil(p^(1/d)), horizontal width dhq and
height h(1+dq²), the number of integer scores is O(d² h q²).
The side volume is at least (dh)^d p h(1+dq²), and h is fixed
at this level. The usual boundary loss is still at most 2/h.

A fixed comparison hits a matched pair with probability at most
1/p. Conditional on the direction, two distinct pairs in a retained
fibre share a batch with probability at most (b−1)/(pb−1) ≤ 1/p.
Thus the expected damage is at most 4/L per comparison. Expose
the grouping after fixing that batch, before inspecting the fresh
winner coins and permutations. The first side size is L^(1+o(1)).
At all higher levels use the field lift as in the lattice proof.
The exponents obey e₁ = 1 and eⱼ = 3eⱼ₋₁ + 2, giving the claimed
bound by choosing L just below n^(1/e_R) and repeating roots.

## Constantly many posterior draws

There is a stronger consequence for the offline question. Given the
ordinary transcript, draw k independent posterior orders, including
their latent construction choices. Call a draw bad if more than δn/4
labels were lost. For each fixed candidate, the conditional probability
of serving a nonbad draw is at most 2^(−δn/64), by averaging the
exposure bound over the finer histories. The candidate may depend
on the transcript. For a **common** candidate chosen after seeing
all draws, the probability of serving at least k/4 nonbad draws is
at most

    2^n · 2^k · 2^(−δnk/256).

Take fixed k > 256/δ. The probability that at least k/4 draws are
bad is at most four times the single-draw bad probability. By
adjusting K and L as above, the same round lower bounds therefore
apply to serving half the draws, with full hindsight and a distinct
nearby witness allowed on every draw.

## An adaptive algorithm on the two-dimensional family

At a parent write a for the child side size and t for the hidden
slope. The lift orders row groups by descending score 2ty+z.
Compare the row at (0,6ap) against the rows

    (a, 6ap−(2j+1)a),       1 ≤ j < p.

These are valid group starts for every t when h ≥ 4. Their horizontal
coordinates are multiples of a below 4aph−4at and their heights
are between 2t(a−1) and 12ap²h−4a(2p²−t²), strictly below the
upper endpoint. The second row precedes the first precisely when
t > j. Thus one batch of p−1 comparisons reveals the slope. All
parents at one level can be decoded together. Recurse into the
known children. Unused rows win and unused columns lose. Finally
compare the two labels of every leaf pair in parallel.

This uses R+1 batches. The parent side size is 48h²a²p³, so the
charge per label at height j is at most 1/(96hⱼ²). The series
converges and the leaves cost at most n/2. This algorithm uses
the public promise construction, including the copy boundaries.
It does not need the artificial exposures from the lower bound.

## Checks

[Lean](../../LinearMatroid/PrefixRounds.lean) checks the leaf
occupancy and trimming arithmetic, the probability recurrence given
the conditional odds, and the slope comparison. The exposure proof,
matrix reduction, union bounds and asymptotic conclusions are written
arguments. The [checker](../../scripts/check_prefix_rounds.py)
computes exact moments, verifies grouped greedy decisions on a binary
translation matrix, and checks the decoder coordinates.
