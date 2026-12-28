# Stopping a sort at unknown, unequal blocks

Fix a test G(P,I) on disjoint label sets. In a strict weight order,
I will be a consecutive interval and P the set of all labels before it.
Singletons and empty intervals pass. Require heredity

    G(P, L ∪ J ∪ R) implies G(P ∪ L, J)

for disjoint pieces. Even heredity just along the actual orders suffices.
Testing uses no comparisons once the sets are known.

**Theorem.** For any joint prior on orders and valid consecutive
partitions A into passing blocks, we can produce a certified consecutive
partition into passing blocks in expected O(n + H(A)) comparisons.
The algorithm sees the prior. Neither A nor its block sizes are given.
The returned partition may differ from A.

Equivalently for any known subprobability weights w on proposals,
one randomised tree costs on each order, for every valid A on it,

    E comparisons ≤ O(n + log₂(1/w(A))).

This removes the small-witness hypothesis of [run advice](../boundaries/RUN_ADVICE.md)
and permits the test to depend on the entire earlier set. In particular
we can now **stop** the [forecast code](FORECAST_CODE.md) at any
minor in a known minor-closed class admitting linear comparison
optimisation. The internal permutations of those leaves cost nothing
to encode. The conclusion here is in expectation.

## Application to minimum bases

Use G(P,I) when (M/P)|I belongs to the class. Include trivial minors.
A subinterval contracts the earlier part and deletes the later part,
so heredity holds. After partitioning, solve each piece independently.
The marginal rank increase of every label is exactly its increase in
the piece minor, so the union is the global greedy basis. A fixed
finite union of such classes works too, as do their direct sums
allowing different classes per summand.

For example, take any tree cutting the actual order into intervals,
stopped at such leaves. Send its node tags and just the internal
forecast packets. Decoding yields an ordered partition. Give a
partition the sum of 2 to the minus code length over its descriptions
(prefix freeness). If the best stopped tree uses L bits, we have
expected O(n + L) comparisons, including the local solutions. This
holds simultaneously on all orders. A single big uniform leaf can
hide factorially many orders even if the tree is extremely short.

This provides a sufficient condition. We have no proof that every
matroid and order admits a linear description with these leaf classes.

## Inserting into a chain without finishing every search

Keep the posterior given **all** answers, including those in other
subproblems. We work on an interval with known label set and preceding
set. Some labels are already in a certified sorted chain of anchors,
initially empty. Process the rest one at a time. Each attempt either
inserts a new anchor in its exact slot or defers x with two anchors
a < x < b. We have compared x to both. At deferral the posterior
probability that a and b belong to different A-blocks is at most .005.

Here is a trial within an attempt. A balanced comparison of x against
an anchor has both probabilities at least 1/4. Call it informative
if the chance of different A-blocks is at least .0001.

* If no balanced comparison exists, one slot has mass at least 1/2
  by the jump in the slot distribution function. Test its bounding
  anchors. On success insert x. On failure start another trial.
* Otherwise ask a balanced comparison. If informative, start another
  trial. If not, run the same choice once more with the new posterior,
  including the slot option. If both comparisons were balanced and
  uninformative and their anchors bracket x, defer it. Otherwise
  restart unless already inserted.

The two exceptional probabilities at a deferral are at most
.0001·16 and .0001·4 by conditioning on the observed answers.
If neither exception occurs the endpoints are in the same block.
A trial ends the attempt or asks an informative question with
probability at least 1/4. Indeed after a first uninformative balanced
test, the second such test has at least that chance of landing on the
other side. A slot test succeeds with probability at least 1/2.

Each informative comparison buys a constant amount of information
about A. Given A with distinct blocks its outcome is determined.
Its prior Bernoulli parameter at this history is in [1/4,3/4].
Thus the conditional relative entropy from a deterministic answer
to this Bernoulli law is at least log₂(4/3). Averaging over A gives
at least .0001 log₂(4/3) bits by nonnegativity on the remaining
cases. The chain rule pays for all informative tests once from H(A).

## The cut that allows just one more comparison

After processing all labels, revisit any deferred label whose bracket
now has probability greater than .1 of having endpoints in different
blocks. Cancel that deferral and make a fresh attempt, keeping all
anchors. Repeat until all outstanding brackets pass this confidence
test. For each deferral the chance of cancellation, measured when
issued, is at most .005/.1 = 1/20. Indeed the histories of its first
cancellation are disjoint, and on each, failure has probability
greater than .1. They cannot account for more failure mass than was
present when the bracket was issued.

Number the final anchors in order. A bracket (a,b) covers the gaps
a through b−1. Starting at the first anchor i, step to the furthest
right endpoint j of a bracket covering gap i, or to i+1 if none.
Repeat from j. Cut at every visited anchor, making it a singleton
and retaining the open pieces between successive cuts. There are
no deferred labels outside the chain.

* A bracket meets at most two open pieces. If the first step meeting
  it ends strictly inside it, the next step can reach its end.
  Thus **one comparison** to the intervening cut suffices to assign
  each deferred label. Interior anchors are already assigned.
* Every piece that can receive a deferred label lies within a
  supporting bracket chosen at the cut. Before any assignments, its
  actual open interval therefore fails G with probability at most .1
  by heredity. A label can go to either of two pieces, so its chance
  of entering a failing piece is at most .2 by a union bound. We
  never condition this estimate on which piece it enters.

Once assigned, all sets are known. Test each piece exactly. Output
passing pieces and recurse on failing ones retaining their sorted
interior anchors. Pieces containing only anchors can always be output
as singletons. A previously promoted anchor never needs reinsertion.
This is why even a very long chain can be used again for free.

## Accounting and pointwise conversion

With T expected attempts and D ≤ T expected deferrals, we have

    T ≤ n + D/20 + D/5,      T ≤ 4n/3.

These charges also hold up to any finite horizon by counting only
retries started so far. If Q counts informative tests in expectation,
expected trials are at most 4(T+Q). Charging even four comparisons per
trial plus one per deferral gives 23n + 16Q. Structural computations
can be enormous. All outputs are certified. If an answer has zero
posterior support, just sort. On supported paths trials always make
new distinctions or insert a label, cancellations require new evidence,
and recursions split at anchors. The empty and singleton cases end
immediately.

For the pointwise claim choose a shortest valid proposal per order
(maximum mass), including a tiny full-support fallback by mixing w
equally with uniform mass on singleton orders. Against any distribution
on orders, entropy of this choice is at most its expected surprise by
the coding inequality. Subtract the constant times that surprise from
each order's cost and apply finite minimax. Trees can discard repeated
queries, so there are only finitely many strategies. The resulting
mixture has the claimed pointwise guarantee, absorbing one extra bit
for nonempty inputs.

[Lean](../../LinearMatroid/Bracket.lean) checks existence of the greedy
step, the two-piece and support lemmas, and the accounting implications
in common integer units. The posterior, entropy, minimax and matroid
arguments here are written proofs.

## Pair forecasts can even contain cycles

Here is an alternative target for the general conjecture. Supply a
tournament T on the labels, predicting which of each pair comes first.
No transitivity is required. Call a pair hard if the closed interval
between its endpoints fails G in the actual order. Write d(x) for the
number of wrong predictions on hard pairs incident to x.

For any known distribution w over tournaments, expected comparisons
on each order are at most

    O(n + log₂(1/w(T)) + ∑_x log₂(1+d(x)))

for every T of positive mass. The output is again a certified passing
partition. In particular, even quadratically many errors on easy
intervals are free. A linear number of errors on hard intervals suffices,
as does concentrating all such edges within n/log n labels. The
algorithm is given neither the hard pairs nor any error budget.

**Proof.** For encoding only, start with singletons and merge adjacent
blocks whenever their union passes. In the resulting partition every
two adjacent blocks have a failing union. Send the ordered sizes in
unary and each label's block index modulo three, costing O(n) bits.

Work separately in each colour. Any two distinct blocks of this
colour have at least two intervening adjacent blocks. Thus every
cross-block pair within the colour is hard by heredity. This is
why three colours work.

For x let s be the number of same-colour labels predicted before x.
The decoder already knows s. Suppose x's block has size m and p labels
precede that block in its colour. Send two counters for x.

* u counts labels in earlier blocks of the colour predicted after x.
* v counts labels in later blocks of the colour predicted before x.

Then s + u − v is p plus the number of votes before x **inside** its
block, so lies in [p,p+m). These disjoint integer ranges are known
from the sizes, hence identify the block exactly. Both counters are
at most d(x). Encode each z by the binary length of z+1 in unary
followed by its bits. This proves the bound by mixing the resulting
partition codes with weights w(T) and applying the theorem above.
Even unary counters alone cost just two terminators per label and
two bits per same-colour cross-block mistake.

In fact a single signed correction moving s to the nearest integer in
the right range suffices. Opposite errors can cancel. The algorithm
does not have to find a tournament or evaluate its accuracy.

Conversely, a valid ordered partition gives a tournament with zero
hard mistakes by ordering across blocks and breaking internal ties
arbitrarily. Thus for **linear description length** this is an
equivalent target. One can now try to build forecasts from unweighted
structure without deciding where the cuts go. This equivalence does
not say that all linear comparison algorithms yield short partitions.

Lean checks the score range, separation and unary arithmetic in
`Bracket.score`, `Bracket.unique_block` and `Bracket.packet`.

[Paying once per packet](PACKET_PRICE.md) replaces a common pass/fail
test by arbitrary prices monotone under trimming. It also gives a
necessary condition on record instances for hidden interval splits.
