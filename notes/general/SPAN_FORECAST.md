# Finding the sorted greedy basis in O(n + r log r) comparisons

[Splitting at flats](FLAT_SPLIT.md) improves the deterministic unordered bound to O(n + r log₂(2+log₂(r+1))).

[One sample for every surviving order](../sampling/UNIFORM_FILTER.md) gives deterministic O(n log₂(2t)) comparisons when Dₜ, the direct sum of t parallel pairs, is excluded as a minor.

[Bucket slices](../pivots/SPAN_GRID.md) adapt the search to ties, partial addresses and a charge per unanchored positive-rank component.

**Theorem (written proof).** Fix a matroid on n labels, with strict
weight order (use public tie breaks). There is a deterministic comparison
tree returning the minimum basis **in increasing order**, using

    O(n + r log₂(r+1))

comparisons in the worst case. Here r is rank. For the unordered problem
one may replace r by the smaller of rank and corank by duality.
Structural computation is free. The tree construction can be enormous.

More precisely, fix any binary prefix code on the possible ordered
greedy answers. On each input the tree needs O(n + length of the actual
answer's codeword) comparisons. No advice is supplied at run time.
This gives O(n + H(ordered answer)) in expectation under any known prior
by rounding information lengths up (give off-support answers a separate
branch of the code). A binary comparison tree also needs at least that
entropy in expectation by the prefix inequality. For a loopless,
coloopless matroid every always-correct path touches every label, since
an untouched one could move to either extreme and switch membership.
Thus even the additive n is necessary there. For the worst case,
put any fixed basis first in any of r! orders. The order term is sharp.

For the stated upper bound encode the winning mask in n bits and its
permutation in ceil(log₂(r!)) bits. Alternatively, encode only a
maximal flag of flats and the jump positions below. Consecutive flats
tell which labels first became spanned at that jump.

## What to predict

Maintain a sorted chain C of some of the labels. A failed attempt to
insert x need only teach us enough to **give up on x** once cheaper
labels span it. If x is a loser, which position would be good enough?

Let p(x) be its unknown position from 1 to n. Let t(x) be the first
prefix length for which the prefix spans x, meaning that adding x
does not increase rank. Thus t(x) ≤ p(x), with equality for winners.
Loops have time zero. Every prefix is spanned by its greedy winners.
Consequently a guess of the ordered answer and an n-bit mask of the
positions of its winners gives a guess of **all** times t(x). No
positions for the losers are needed.

For instance, in a direct sum of pairs of rank one, both labels in a
pair share the earlier position. A probe that puts the later label to
the right of that position may do everything we need, even if hundreds
of insertion slots remain possible for it.

## When may we give up?

Each pending x has lower and upper endpoints in C, initially the two
sentinels. Store endpoints by identity. They strictly bracket x. Pick
any pending x with **earliest lower endpoint** a. If the chain through
a spans x, discard x permanently. Otherwise attempt one probe below,
then choose afresh. A successful insertion makes x a permanent chain
member. Discards and insertions remove x from the pending set.

**Invariant.** At that visit the chain through a spans the whole true
prefix through a. Indeed no pending label can lie there. Every earlier
discard has a permanent witness of still cheaper chain members.
Transitivity of span proves the claim. Take the lower sentinel at
position zero and the upper at n+1.

Hence if a probe is needed, p(a) < t(x) ≤ p(x). Conversely, whenever
we raise the lower endpoint to a pivot at or beyond t(x), x will
be discarded on its next visit. It need not be spanned yet at the
instant we raise the endpoint. This delay is the reason for the
minimum rule.

## Predicting slots during insertions

Keep weighted records of all guesses for the answer and position mask.
Include the [binary tree of ranks](GAP_FORECAST.md#2-a-message-chosen-after-the-chain-is-built)
for the chain insertions in each record. Its inorder traversal is
1,…,n and its shape takes 2n+1 bits by preorder with null markers.
Each current gap has an unused subtree. On insertion into that gap
use its root as the new pivot's guessed position, replacing the
subtree by its children. Delete the record if that subtree is empty.

For any finite run one tree really works. Take the first insertion
in each gap as the root recursively, filling unused intervals arbitrarily.
This works even though the choice of gaps depends on the votes. All
trees participated from the start. No prediction of the sequence in
which the gaps are used is needed.

Give each record initial weight 2 to the negative total bit length.
The sum is at most one. For a probe of x, predict the slot **immediately
before** the guessed t(x), i.e. the number of chain positions strictly
less than it. Slots are numbered from zero. Remove predictions outside
the bracket of x. The true record survives by the invariant.

Choose the first slot z where cumulative mass is at least 7/8 of the
remaining mass. Compare x to its endpoints, omitting sentinels.

* **Hit.** Insert x and update the trees.
* **Left miss.** Set the upper endpoint to the slot's left pivot.
  Delete all records voting at or to the right of z. Indeed even
  p(x) precedes that pivot, so the true forecast is strictly left.
  At most 7/8 of the mass remains.
* **Right miss.** Set the lower endpoint to the slot's right pivot.
  Multiply the weights of records voting strictly right of z by four.
  Total mass grows by a factor of at most 1+3/8. If the true record
  receives no boost then t(x) is at or before the new lower pivot.
  The next visit is a free discard.

In particular a right miss never rules out a cheap spanning witness
merely because x itself was expensive.

## Accounting and termination

Consider any finite prefix. Let D be the true record's length, L and
R the counts of left and right misses, and B the boosted right misses
for that record. By the next-visit argument R ≤ B+n, including pending
discards. The true record is still present. Therefore

    2^(−D) 4^B ≤ total mass ≤ (7/8)^L 2^R,
    B + floor(L/6) ≤ D+n.

Here (7/8)^6 ≤ 1/2. There are at most n hits, so at most 6D+8n+5
probes, each using at most two comparisons. Discards also number at
most n. This uniform bound proves termination. Run greedy on C for
free. Every omitted label was spanned by strictly cheaper chain
members, so every prefix has the same span as its chain portion and
the answer is exact.

## Shared keys and several queries

For a fixed family of matroids on the same n keys, let U be the union
of their greedy bases, listed in true order. The same cost holds with
**one codeword for U**, however many matroids there are. Greedy on U
recovers each individual answer since U includes all its winners.
Use the maximum of the individual first spanning times for each key,
and discard only when all matroids span it. The invariant applies
separately to each matroid. The final chain returns even the joint
order on U. In particular for u = |U| the cost is O(n + u log₂(u+1))
on that input. This covers set minima by using rank one on each set
and loops elsewhere. It also covers the union of the keys in a batch
of bases with a common weight order.

## What would decide the unordered problem?

The sorted result makes one loss explicit. In the balanced case we
may be paying for a permutation even when the membership mask is
certain. For example, on independent pairs with the first member of
each pair promised cheaper, their mutual order can still be uniform.
On unrestricted inputs one comparison per pair solves membership.

Here is a test for avoiding this loss. Take the
[hard prior](../prediction/LOCAL_RECORD.md) with price a comparable
to the reciprocal of the worst optimal expected comparisons per label
through N. After an experiment with transcript T costing c in expectation,
choose any batch on a common restriction of m keys, using a common order.
Let U be its ordered union as above. Suppose T and U together determine
the memberships of k original labels on the support of the prior.
Then

    E k ≤ O(a) (c + E m + H(U | T)).

Condition on each transcript, run the corresponding code tree and
apply the prior's certification bound to this whole experiment.
Include random seeds in T. The same statement holds for several
batches run sequentially with the sum of their conditional costs.
One may reverse the order separately for different batches.

Thus it would suffice to find, for every such prior, a nonempty
experiment with positive expected certifications and right-hand
parenthesis O(E k), with a universal constant. Even a small local
experiment would suffice. Conversely a general linear solver can
simply certify everything in T. The missing construction is how to
choose such local queries without paying for too much irrelevant
order. For a negative resolution one needs a family hard against
**all** comparison trees, including those that never order the winners.

A direct consequence uses the unused rank inequality (2) in
[the same note](../prediction/LOCAL_RECORD.md). Take any two sets
A,B, write m = |A △ B| and f(A) = rank(A) − E|A ∩ G| for the true
optimum G. On the symmetric difference contract the intersection
and restrict to the union. Let J be the sorted optimum of this minor
or its sorted dual optimum under reversed weights, whichever has
smaller entropy. Then

    0.1735 m ≤ 2.001 (f(A)+f(B)) + O(a) (m + H(J)).

Indeed the slice solver there may use the induced prior. On any
sequence witnessing failure of linearity, two sets with total slack
o(m) therefore force Ω(m/a) bits of order entropy on **both** sides
of their difference. In particular the smaller rank s there must
satisfy s log₂(s+1) = Ω(m/a), using the mask and permutation code.

### An exact lower-bound target

There is a finite adversary test that goes in both directions. Seek
matroids and distributions on orders for which **every** experiment
of expected cost c certifies at most ε c memberships in expectation,
with ε tending to zero. Count all labels forced by the positive-mass
orders at each leaf. The local record gives precisely this if linearity
fails. Conversely a correct solver certifies n and must then cost at
least n/ε on average. This equivalence is for worst-input expected
cost, allowing randomisation.

For a fixed prior, the test is a recursion. Start with its support S.
At any nonempty remaining support Q let k(Q) count forced labels.
Compute V(Q) as the maximum of k(Q) and, over comparisons splitting Q
into two nonempty parts, the conditional average of the two child
values minus ε. Each child is smaller. Induction gives the best
expected final number forced minus ε times future comparisons.
Random mixtures cannot improve the maximum. The proposed obstruction
holds exactly when V(S)=0. One could prove it by upper bounding V with
a potential zero at S, at least k everywhere and increasing by at most
ε in conditional expectation under every split. The difficulty is
constructing such priors or ruling them out uniformly in size.

## Checks

[Lean](../../LinearMatroid/SpanForecast.lean) proves preservation
under discard and insertion, the minimum-endpoint span lemma, final
greedy equivalence and the numerical bound from a ledger of mass
updates and surviving weight (for fixed-length records pad to 2^D unit records
before pruning, with the variable-length version proved above). The code construction, votes and their connection
to that ledger are written proofs. The [small checker](../../scripts/check_span_forecast.py)
enumerates all labelled matroids on one to four labels and every order,
using uniform records for a fixed matroid. It checks the delayed
discard even when the forecast time equals a pivot position.
