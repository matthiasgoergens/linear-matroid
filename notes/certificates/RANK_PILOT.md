# Paying for rank instead of the number of cheaper keys

[Learning a hidden flat](FLAT_MENU.md) allows a linear number of paid deletions generated in O(n/log n) steps in a public closure system.

The [paid menu theorem](PAID_MENU.md) can now use a **bounded
codimension flat** at each target. Given the public deletion A
work in N = M ∖ A. An option at x names any flat F avoiding x
with r(N) − r(F) ≤ d+1. It passes if x wins after contracting F
and removing the additional exceptional keys outside F. The
benchmark is still allowed a common hidden deletion H. In applying
this test we keep the contraction fixed even when H meets F.

For every fixed d this costs expected linear comparisons, including
choosing among exp(O(n/log n)) plans. Each plan may name a constant
number of options per target. We recover the best hindsight score
up to εn in expectation with the same deletion budgets and fees.
Each reported winner is certified on all extensions. Structural
work may be exponential.

There is no limit on how many cheaper competitors lie outside F.
In a rank-two quotient, for example, they can fill an arbitrary
parallel class avoiding the direction of x. The parallel class
need not be named, even as a local option. There can be arbitrarily
many such classes, each arbitrarily large. With d = 0 this reduces
to the ordinary cocircuit test.

More generally we may take F of **any** codimension if we also
require the earlier keys outside F to have rank at most d in N/F.
In both versions x increases rank over F together with all remaining
cheaper keys outside F. Hence x wins after the deletions by
diminishing returns. The information lower bound for hard priors
in the paid menu theorem applies unchanged to these broader plans.

## A useful adaptive primitive

A deterministic client asks at most q successive set minimum or
maximum queries, each depending on the answers so far. Its entire
conversation on n labels can be answered exactly in

    O(n + q log₂(2n))

expected comparisons on every strict order. In particular a sequence
of O(n/log n) fully adaptive queries is affordable. This also solves
the [shared heap](../heaps/SPLITS.md#a-second-evaluation-order) with
that many removals, including all the identities and underflows.
Public empty queries can be answered locally.

Here is the short reduction. Fix an arbitrary prior and use the
[adaptive hidden cut theorem](../batches/ADAPTIVE_CUT.md#the-more-general-statement).
Use the star of comparisons from each minimum to the other members
of its set, reversing the star for a maximum. These stars suffice
to reproduce the conversation by induction. Colour each distinct
returned label independently red with probability half and leave
all other labels blue. Conditional on the true order every star
edge crosses with probability half, since at least one endpoint
is a returned label. The answer transcript has entropy at most
q log₂(2n) by padding. Given the colouring the red order has entropy
at most log₂(min(q,n)!) ≤ q log₂(2n). Thus the mutual information
term costs at most q log₂(2n). Apply finite minimax over correct
comparison trees to get the worst-order Las Vegas bound. We can
prune repeated comparisons and use rational mixtures with constant
slack. For random clients in this note just fix the external coins
first, with a uniform bound over tapes.

In fact for any sufficient forward graph determined by the transcript
and having a vertex cover of size s on that run, colour a random
subset of the cover red. The same proof gives expected cost
O(n + H(transcript) + E log₂(s!)) under the given prior. Every arc
crosses with probability half, so the actual extremal pointers do too.

## A deletion pass that works without knowing the good rows

Suppose m slots each have a hereditary test on their surviving cheap
keys. In at most b adaptive extrema queries a slot can either certify
success or exhibit a forbidden subset of at most b surviving keys.
We assume the queries of a slot depend only on its local answers and
public data including the current deletion. Fix any hidden H. Call
slots passing after deletion of H good. Do not discard a slot when
its threshold label is deleted as a key.

Start with K empty. Repeat t times with replacement.

1. Draw one uniform slot and run its test outside K.
2. On failure add the whole forbidden witness to K.

We have |K| ≤ bt. Let M be the number of good slots still failing
at the end. Then

    t E M ≤ m |H|.                                           (1)

Indeed every draw hitting a currently failing good slot removes at
least one previously unremoved key of H. Otherwise the witness would
forbid success even outside H. At most |H| such draws can occur on
any tape. Conditional on the past their probability is exactly the
current miss count divided by m, and the miss count never increases.
This proves (1). It holds for each fixed H without any independence
assumption between K and the hidden weights.

The sequential pass costs expected O(n + bt log₂(2n)). Now inspect
every slot against the final K in b rounds of simultaneous extrema,
using [batched maxima](../batches/SPARSE_MAXIMA.md) and their reverse.
This costs expected O(b(n+m)). For constant b, m = O(n) and
|H| ≤ Cn/ℓ with ℓ = ceil(log₂(2n)), take t = ceil(Ln/ℓ). Any
fixed positive error fraction can be achieved by taking L large
enough, and |K| = o(n). This pass alone does not require a menu.

## What can a slot accept?

Write P for the surviving cheap keys in its public support U. Keep
a list R of recorded members of P, initially empty. The following
conditions on the public test suffice.

* Acceptance is hereditary. For an acceptable R we know a safe set
  S(R) containing R whose every subset is acceptable.
* Appending any y outside S(R) either makes R unacceptable or
  strictly lowers a nonnegative integer initially at most d.

Ask for the minimum of the threshold label and the keys outside
S(R) still available in U. If the threshold wins we have P ⊆ S(R).
Otherwise append the answer. An unacceptable list itself is a
forbidden witness. This takes b = d+1 queries at most. Options
rejecting the empty list can be dropped.

For the rank application, use the rank function u in N/F. Accept
R if u(R) ≤ d and u(R+x) > u(R). Take S(R) to be its closure in
the quotient intersected with U, and use d−u(R) as the integer.
If the quotient has rank ≤ d+1 the rank bound is automatic on
every list not spanning x. In particular the final inspection
learns enough of the cheaper span, without learning its entire
membership or sorting any parallel class.

## Connecting the pass to the menu learner

Keep the sample size k = ceil(Qn/ℓ) and constants of the
[selection proof](PAID_MENU.md#proof-of-selection). Make three changes.

1. Define the population benchmark for a plan using an auxiliary
   deletion of at most a(d+1)k keys, where a bounds options per
   target. The disjoint-bundle proof already uses at most that many.
   On a nonfree draw reserve the forbidden witnesses from the tests
   for every option. Each has size at most d+1.
2. A state requests a key y at a selected draw only outside the
   current safe set for that draw's option, excluding globally
   ignored keys. A marked state may ignore y or append it at the
   dearest requesting draw. On the good path every append outside
   H is acceptable by heredity, and there are at most d per draw.
   At any saved state a forbidden witness cannot fit inside the
   safe set. So every selected nonfree draw still forces a distinct
   ignored or outstanding key. This is a snapshot argument. We do
   not require the safe sets to grow monotonically.
3. Run the new deletion pass on all option slots of the returned
   plan with fresh randomness. If none exist, abstain. Fix an
   auxiliary deletion attaining its population benchmark before
   the pass. At most an slots and a(d+1)k hidden keys give expected
   misses at most a²n(d+1)k/t. Take t = ceil(Lk) for sufficiently
   large constant L. The loss also includes at most 2(d+1)t for
   deletions and dropping deleted targets. Thus for sufficiently
   large n the expected recovery loss is at most ηn/100 as required.
   For bounded smaller sizes sort directly as in the original proof.

This proves the claimed extension with the same sample score and
comparison order. The important scale match is that the sample proof
only leaves O(n/log n) hidden keys. A linear number of hidden keys
would make this sequential pass too expensive.

[Lean](../../LinearMatroid/RankPilot.lean) proves the expectation
inequality by summing all tapes, given monotonicity and the one-step
charge. It also checks the local trace bound and constructs the rank
rule from rank monotonicity and persistence of dependence. The entropy
bound, minimax, sampling transfer and algorithm composition are written
arguments. The existence of good plans on every matroid remains open.
