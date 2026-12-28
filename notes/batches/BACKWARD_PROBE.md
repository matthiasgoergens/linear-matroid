# A later obstruction predicts an earlier probe

[The cocircuit test](COCIRCUIT_PROBE.md) proves coverage for adaptive requests with bounded circuit or cocircuit size, including overlapping set extrema.

A single comparison can add predecessors to thousands of keys.
The [moving-cut bound](MOVING_CUT.md) paid separately for each
affected key. Here we eliminate that charge when the pairs that
rarely separate have bounded degree. In particular the auxiliary
algorithm can take **full transitive closure** after every comparison,
even if its choices depend on every probe so far.

The idea is to look at the last probe of a key that needs a new
lower bound. If an old predecessor lies inside the interval returned
by that probe, it can predict the reply. Otherwise follow a path
back to a new comparison. One comparison can have many consequences,
but only a few that escape this prediction.

## The bound

Use [paired probing](PAIRED_PROBE.md) with the growing public
order P of [moving cuts](MOVING_CUT.md). Allow any initial certified
P. Between failed scans the auxiliary algorithm adds directed
comparisons and takes transitive closure. Let L be the expected
number of auxiliary comparisons and M the expected number of added
generators. Ordinarily M ≤ L. Count any previously inferred pairs
inserted as new generators in M as well. Existing transitive
consequences are free.

Let Π be the random strict order on n keys, T the conversation of a
deterministic adaptive greedy client, D the union of its true need
relations and C a hidden red-blue colouring sampled given Π. Write
J for the mutual information between the two induced suborders
conditional on C. Fix h ≥ 1. Given Π, call v near x if v = x or

    Pr[C(v) ≠ C(x) | Π] < 1/h.

Assume at most d labels are near each x, counting x itself.
The relation can depend arbitrarily on Π. Nobody has to encode
it. For example, independently colouring whole hidden groups of
size at most d works for h = 2 when the groups are determined by
Π. For a random latent partition of maximum size k, take h = 4
and d = 2k. Near distinct labels then have conditional probability
above 1/2 of being group mates.

Use m = ceil(16h(2h+1)) + 2 in the posterior gap searches. Let F
be the expected number of failed scans. As before, keep only arcs
of D crossing C to form E. Let W count in expectation the rounds
with a [scan obstruction](MOVING_CUT.md#statement) in

    R = (E ∪ E P) ∖ P.

Suppose F ≤ b + hW. For example, except for b rounds in expectation,
it suffices to have some obstruction from a direct D edge whose
ends are not near, possibly followed by a public step. That direct
edge survives with probability at least 1/h. In particular when
d = 1 this holds with b = 0 by the poset scan lemma.

**Theorem.** For fixed h the total expected comparison count is

    O_h(b + d(n + M) + H(T) + J + L).

For one matroid H(T) ≤ n. For fixed h,d and linear auxiliary work,
a linear shared-information bound and a linear exceptional-round
allowance suffice. The proof does not assume that few labels gain
new public predecessors. It does still need coverage. Even one
unseparated pair may obstruct repeated searches.

## Only reset a lower boundary when needed

All freezes, targets and resets below are for analysis. The solver
probes the two named keys as usual. Use numerical raw boundaries
aⱼ and uⱼ. A point uses its own position on both sides.

Retain the upper freeze rule of the moving-cut proof. When a key
is probed and its raw interval no longer contains an outgoing
R-neighbour, freeze the upper endpoint if still unfrozen. This
bound stays below or equal to every future successor position.
Indeed a future arc i → j requires a direct i E k with k = j
or k P j. Transitivity rules out i P k, so i → k was present
at the earlier freeze.

Similarly freeze an unfrozen lower side after its own probe if no
incoming neighbour is inside. Save the public order at the time
of this freeze as P₀ for that key. **Do not reset on arrival of
new comparisons.** Immediately before probing a nonpoint j with
a frozen lower side, discard that freeze and its target only if

    some k satisfies k P j, not k P₀ j, and tₖ > aⱼ,             (1)

where t denotes true position. Use the current raw boundary in
(1). Promotion permanently freezes both sides. There is no reset
between this test and the probe.

At a lower freeze assign the maximum saved upper boundary of
current predecessors with frozen upper sides. At an upper freeze
assign the minimum saved lower boundary of current successors
with frozen lower sides, **using only arcs already present at
the successor's lower freeze**. Both targets are valid by upper
persistence and the snapshot condition respectively. Ignore
empty targets. A target persists until its owner's side resets,
even if its supporting arc disappears. Equality of numerical
boundaries suffices for separation since nonpoints use open
intervals.

## Why a covered round still gives a charge

If either probe resets, select its newly unfrozen lower side.
Otherwise the following
checks apply to the intervals at the start of the round.

* An outgoing neighbour inside y forces an unfrozen upper side
  by persistence.
* An incoming neighbour i inside y forces an unfrozen lower side.
  If it were frozen, i → y could not have been present at its
  freeze. A new incoming arc must use i E k P y for a new public
  predecessor k, and tₖ > tᵢ > aᵧ forces (1).
* For an arc y → x with overlapping slots, consider y's upper
  side and x's lower side. If both are frozen, the arc was already
  present at the lower freeze of x. Otherwise y E k P x for a
  new predecessor k. Upper persistence gives
  aₓ < uᵧ ≤ tₖ, forcing (1). If x is a point this is impossible
  since tₖ < tₓ. Thus the later of the two freezes saw the arc
  and assigned a target that is still pending. An arc present
  at the lower freeze and now stays present in between by
  monotonicity of P.

The selected side is unfrozen or pending immediately before
its probe. The other probe cannot change that status. Charge a first freeze
or a discharge once per side. If neither happens, the light
reply still contains a neighbour or a pending target. These
replies are predictable as below. For expected reset count U
and expected number Z of probes correctly predicted by any of
our guesses,

    W ≤ 4n + 2U + Z.                                           (2)

## Look back exactly one probe

Every reset of j has a preceding probe of j since the current
lower freeze was made on a probe. Its reported interval is the
current raw interval, since no other key changes it. The reply
was light because j remains a nonpoint.

At **every** probe of j add one guess to the decoder. Use the
latest opposite-colour public predecessor of j at that time.
The opposite record can identify this key from its own suborder.
For the moment count probes whose returned open interval
contains a public predecessor v that is not near j. Whether
such a v exists depends on Π alone. Choose one without using
C. With probability at least 1/h it has opposite colour, and
then the latest opposite predecessor is also inside. Thus the
expected number of such probes is at most hZ. A probe can be the
preceding probe for at most one reset.

For a remaining reset choose a witness k of (1).

* If k is near j, charge the pair (k,j). It cannot be used
  again since any replacement freeze will include k in the
  public predecessors. There are at most dn such pairs.
* Otherwise take a path from k to j using relations already
  public at the preceding probe and generators added since.
  The whole path cannot be old since k lies inside the earlier
  reply. Let u → v be the **last new generator along the path**.
  Its suffix is old, so v = j or v was an old predecessor of j.
  In the latter case tₖ ≤ tᵥ < tⱼ puts v in the earlier interval,
  forcing v near j. Charge this generator occurrence and j.

Each generator with head v is charged for at most d choices of j
by symmetry of nearness. For a fixed j the time windows between
consecutive probes are disjoint. This proves

    U ≤ d(n + M) + hZ.                                         (3)

The choice to attempt a reset can be correlated with C. This is
why we counted **all** earlier intervals containing a non-near
public predecessor before restricting to those used by resets.

## The information estimate

Use the two records of [moving cuts](MOVING_CUT.md#predict-replies-without-naming-the-obstruction).
Share C,T, both chain insertion tapes, and three bits per probe
for a reset just before it and the two freezes just after it.
Use a fixed-width length field of O(log(n+2)) bits. These data
and the public prefix reconstruct all snapshots and targets.
The records do not need the near relation, the path, or even
the identity of the witness k.

The opposite record guesses one light group per direction using
the pending target or the extremal opposite-side predictor of
the current graph. Use the state just after the reset bit. For
a derived incoming arc with both endpoints on the same side,
the opposite-colour middle key lies between them. The third
guess uses public predecessors as above. Each guess uses the
gap preceding a point if necessary. Strict containment gives a
correct guess.

At a public history the hit probability under independent draws
of the reply and opposite record is at most 3·2^(−m). With V ≤ 2F
expected probes the same binary divergence calculation gives

    (m−2) Z ≤ J + H(T) + O(n) + L + 4V.

Three bits are for the flags and one is the divergence loss.
By (2) and (3),

    F ≤ b + 4hn + 2hd(n+M) + h(2h+1) Z.

The chosen m absorbs half of V, as required. Only the price
of the auxiliary comparisons and the number of generators
enter the bound, even though their identities depend on search
replies.

## Example of the change count

Start with a known chain of k keys followed by k otherwise
unrelated leaves, all known to exceed its last key. Add k fresh
keys, one at a time, comparing each with the first chain key.
On the branch where they all precede it, each comparison gives
all k leaves a new predecessor. This gives at least k² changes
if a failed scan intervenes between updates. The generator
account has only k additions. This illustrates the difference
between the two charges, independently of the number of rounds
a particular client actually needs.

[Lean](../../LinearMatroid/BackwardProbe.lean) proves the old
suffix decomposition, the earlier-interval or near-head
alternative, the stale-bound implication, disjointness and
one-use inequalities, and the final absorption. The probabilistic
charging argument and the full algorithm are written proofs.
