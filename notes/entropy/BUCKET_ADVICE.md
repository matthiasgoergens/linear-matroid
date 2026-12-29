# Learning ordered buckets from unreliable advice

[Deterministic retries](../entropy/BUCKET_RETRY.md) recover ordered buckets with unknown deletions and simultaneous guarantees for every correct partial proposal.

[Deterministic multiselection](../pivots/PREFIX_MENU.md) turns short prefix
lists into exact smaller problems. With 2^d options per cut the
worst comparison rate is within constant factors of 1 + the
general rate on at most d labels.

**Update.** [Hidden subsequences](../lower-bounds/HIDDEN_CHAIN.md) allow advice to
order just the winners, or just the errors of a reference prediction.

**Update.** [Run advice](../boundaries/RUN_ADVICE.md) permits arbitrary block sizes
when the stopping rule has small forbidden witnesses.

Suppose n labelled items have an unknown strict order. A proposal
partitions them into an ordered list of buckets of size at most b.
It says nothing about order inside a bucket. A proposal has error
h if deleting h labels suffices to make it correct. Equivalently
the surviving bucket indices never decrease in the true order.
For b = 1 this is deletion distance from a proposed permutation.

**Menu theorem.** Given L proposals, if one has error at most h,
we can return **certified** ordered buckets of size at most b on
all but at most 16h labels. The expected cost on every promised
order is O(n + log L) comparisons. The omitted labels are named.
The new buckets need not be proposed ones. Structural work can
be exponential. We need a bound h for this guarantee.

In particular a menu of exp(O(n)) orders can have a single useful
member and a linear number of arbitrary misplaced labels. For b = 1
we can replace 16h by 4h. No attempt is made to identify the proposal
or its exceptional labels. This extends the range of menu sizes in
[order repair](../repair/ORDER_REPAIR.md) for these special promises.

**Prior theorem.** For any joint law of the true order, a hidden
proposal A and a hidden deletion set D witnessing agreement, we can
obtain certified buckets with

    E comparisons = O(n + H(A)),    E omitted ≤ 16 E |D|.

For b = 1 the last factor is 3. Logs and entropies are binary.
The algorithm has the law, with neither hidden variable supplied.

## Matroid consequences

* On a sorted subsequence with u omissions, any matroid has at most
  2u labels left to solve. Compute the two greedy answers on the
  subsequence with the omissions deleted and contracted. Their
  [difference](../boundaries/BOUNDARY.md) has size at most u. All other labels
  of the subsequence are decided by predecessor inclusion. Sorting
  the omissions and merging also gives the full order in
  O(n + u log(u+1)) comparisons.
* For buckets the same reduction works by solving one restriction
  and one contraction problem per bucket. In each of the two scans
  contract all preceding retained buckets. Each problem has size at
  most b. No interleaving comparisons are needed for these two scans.
  Under the prior theorem this leaves expected size at most
  32 E |D|, even if the identities of the omissions are adversarial.
* In the [affine example](../prediction/AFFINE_ORDER.md), even an arbitrary
  matroid on those labels admits a linear-comparison certified
  subsequence with ≤4h omissions for an unknown affine order with
  h arbitrary moves. There are at most 2^(m²+m) proposals on
  n = 2^m labels. The stronger exact bound for that example uses
  its particular matroid and exact promise.

### Combining low and high entropy

Fix a bucket size b. Write A for the **actual** consecutive groups
of b labels (last possibly shorter), and Πᵢ for their internal orders.
For each realised A = a let

    Δᵢ(a) = log(|aᵢ|!) − H(Πᵢ | A=a).

Every matroid admits an exact algorithm of prior expected cost

    O(n + H(A) + E ∑ᵢ Δᵢ(A)).                                (1)

Apply the prior theorem without deletions. To recover the exact
group boundaries, split any output bucket that straddles a multiple
of b by linear selection. Each needs at most one split. Forget the
transcript except for A. Optimise each group after contracting all
earlier ones, using the [entropy-deficit algorithm](ORDER_ENTROPY.md)
on its conditional marginal law. This proves (1) without independence.
On impossible branches one can sort outright, so the algorithm can
be made correct on all orders.

For example use any distribution on exp(O(n)) ordered equal-size
partitions. Inside each block take the same random permutation of
the labels in label-number order, uniform independently of the
partition. At b = √n with n square the joint order entropy can be
O(n), or take exp(Θ(n)) partitions and independent uniform orders
inside instead for entropy about half that of a uniform permutation.
The bound is linear in both cases. More generally, given a cheap
preparation transcript T, one can use H(A | T) in (1), still using
the original Δᵢ by forgetting T once the true A is known.

### A necessary test on hard priors

On any [record-rate sequence](../prediction/RECORD_RATE.md) resisting all O(n)
experiments with linear posterior gain, no menu of exp(O(n)) **total
orders** can be within o(n) deletions with probability bounded below.
This includes menus selected after O(n) expected comparisons.

Indeed condition on a successful close proposal and use the menu
theorem with the indicated deletion bound. Cap the additional
comparisons at a sufficiently large constant times n. This gives
a certified chain missing o(n) labels with probability bounded below
under the original prior. Certification works even off promise, with
failure allowed. Thus on those leaves all but o(n) membership bits
are known. For initial marginals p and any binary answer G,

    ∑ (Gₓ−pₓ)² ≥ (∑ pₓ(1−pₓ))²/n,

since each absolute deviation dominates its initial variance. The
record-rate priors have variance above n/192, giving linear expected
gain, a contradiction. This allows substantial uncertainty about
the entire order and needs the menu to work only occasionally.
It does not exclude a hard prior with simple *basis* descriptions.

## Proof of the prior theorem

Choose an independent anchor sample S at rate 1/b. Learn a sorted
chain of surviving anchors, then locate each surviving nonanchor
between consecutive anchors. An anchor can be retired during either
phase. Use the exact posterior given the sample and the comparisons
so far. We only ever drop a label in these phases when its posterior
probability of belonging to D is at least 1/3. Each label is dropped
at most once. Conditioning at its first drop and summing gives

    E drops ≤ 3 E |D|,    E anchor drops ≤ 3 E |D|/b.

The second inequality uses independence of the sample from D.

### Inserting or locating a label

Process anchors first in fixed label order, then nonanchors. For
the pending label x and current chain remove eligible drops before
each attempt. If x drops, move on. Otherwise inspect the posterior
probabilities that each chain label precedes x. They decrease weakly
from a sentinel probability one to a sentinel probability zero.

* If any probability lies in [1/4,3/4], query that comparison and
  start the attempt again.
* Otherwise consecutive probabilities differ by at least 1/2
  somewhere. Test that slot with at most two comparisons to its
  bounding labels. Treat the attempt atomically. On failure retry.
  On success insert an anchor, or record the nonanchor's gap.

The second type succeeds with conditional probability at least 1/2.
There are at most n successes and hence at most 2n such attempts in
expectation. Every failure learns a new comparison, as does every
balanced query. Cache outcomes. Retiring anchors only coarsens gaps,
so previously certified relations to surviving anchors persist.
The process terminates and uses only finite trees. On zero-mass
branches one can fail explicitly or finish by ordinary sorting.

### Why balanced comparisons are affordable

Let Z = (A,D), of entropy at most H(A)+n. At a balanced query its
answer has entropy above 4/5 of a bit. Conditional also on Z the
answer is determined unless an endpoint is deleted by D or both
belong to the same proposal bucket. If the current conditional
probability of that last event is c, the expected information about
Z is therefore at least

    4/5 − 2/3 − c = 2/15 − c.

The chain rule bounds total expected information by H(Z). The sum
of the conditional collision probabilities has expectation at most
n. Indeed on every path all balanced comparisons are distinct and
touch an anchor. In a bucket of size s the expected number of ordered
pairs of distinct labels with second endpoint sampled is s(s−1)/b.
Sum over buckets. This calculation is taken before any selection by
the algorithm and covers arbitrary correlations in the hidden order.

Thus the anchor and location phases cost O(n + H(A)). For b = 1
we are done. For b > 1 the remaining gaps need not be small.

### Handling gaps without knowing retired positions

Fix the final transcript including the sample. For a gap let g be
the known number of retained nonanchors in it. Write l for the true
number of **all** labels strictly between its two surviving anchors,
using sentinels at the ends. Write r for the number of sampled labels
in that open interval. These r anchors have all been retired.
The algorithm need not know l or r. In particular an early retirement
might precede the insertion of both bounding anchors.

Call the gap crowded if l ≤ 4br. If its posterior probability of
being crowded is at least 15/16, omit its g labels. Otherwise refine
them by repeated linear selection into buckets of size at most b
in O(g + g²/b) comparisons. Keep surviving anchors as singleton
buckets. The expected extra omissions are at most

    (16/15) E ∑_{crowded} g
      ≤ (16/15) 4b E anchor drops ≤ (192/15) E |D|.

Together with initial drops this is below 16 E |D|. Conversely the
expected sum of g²/b on refined gaps is at most 16 times its expected
sum on noncrowded gaps. Both transfers follow by conditioning on the
final transcript, since g is known.

Here is why the latter sum is O(n), even with adaptive retirements.
Charge l/b to each position in a noncrowded gap. From any such
position, at least one direction inside the interval, counting the
position itself, has length t ≥ l/2 and contains fewer than t/(2b)
sampled labels. For any fixed position and direction, conditional on
the entire order before sampling, let N_t count sample hits in the
first t positions along that ray. Then

    exp(9t/(16b) − N_t)

is a nonnegative supermartingale starting at one. Indeed each
expected multiplier is exp(9/(16b))(1−(1−1/e)/b) ≤ 1. Stopping at
the first deficient prefix of length at least u, or at the end,
bounds the probability of any such prefix by exp(−u/(16b)).
Thus the expected maximum deficient length in either direction is
O(b) by the geometric tail. This pays O(1) per position and completes
the proof.

## From priors to menus

Consider any prior on the finite promised orders. Choose one good
proposal and witness per order, giving H(A) ≤ log L and |D| ≤ h.
The prior theorem uses at most C(n + log L) expected comparisons.
Omissions have expectation at most (3 + 192/15)h, or 3h for b = 1.
Markov's inequality gives an absolute positive success probability
for meeting the stated omission limit, also when h = 0. Cap the
comparison count at a large enough constant times n + log L so an
absolute positive probability remains. Failure is observable.

Finite minimax now gives a mixture of capped trees with success
probability bounded below on **each** promised order. Use trees
whose successful leaves certify their claims on all orders by
actual comparisons. Repeating with fresh randomness until success
proves the menu theorem. Off promise use only capped trials if
termination is needed. Neither minimax nor the posterior search
asserts an efficient implementation in ordinary running time.

## Checks

[Lean](../../LinearMatroid/BucketAdvice.lean) proves the slot dichotomy,
finite charge inequalities, persistence after retirement and the
residual budget. The information argument, gap concentration,
minimax and composition with matroid solvers are written proofs.
[The checker](../../scripts/check_bucket_advice.py) exercises the Bayesian
algorithm on finite priors, checks chain and gap certificates by
transitive closure, and uses sorting in place of final multiselection.
It does not implement the minimax compiler.

[Keeping retired anchors](../pivots/RETIRED_ANCHOR.md) handles unequal
packet sizes and arbitrary local prediction prices on matroids.
