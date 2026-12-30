# Late winners can dominate one call

The [reinsertion estimate](BATCH_INSERTION.md#the-accounting-over-the-entire-recursion)
counts Uᵢ, the winners in a failed batch never sampled through trial
i. We could bound them by Bᵢ, all winners in that batch. Here is a
reason to keep the distinction.

Consider just one call immediately above exact terminal solves.
Use the actual geometric retries with q = 1/32, trial numbers
starting at zero, and zero counts for unreached trials. Put
w = 32/31. On binary matroids the ratio

    E Σᵢ w^i Bᵢ / E Σᵢ Bᵢ

is unbounded. In the same examples

    E Σᵢ w^i Uᵢ = O(E Σᵢ Bᵢ).

Even the forced-retry counts of fresh winners can grow arbitrarily
fast relative to the first trial. So a proof comparing each trial
to trial zero on the same input would have difficulty. This is a
**single-call** separation. It does not rule out a global bound
across depths, even for B.

## A switch controlled by the missing triggers

Use unit rows t₁,…,tₖ, e, z₁,…,zₙ in a binary vector space. Here n
counts targets only. Write u = e + Σⱼ tⱼ. The price order is

1. k outsider triggers, one copy of each tⱼ,
2. n outsider targets, one copy of each zᵢ,
3. the row e,
4. backup outsiders, first copies of u, then copies of each u+zᵢ,
5. all remaining rows.

Make n copies of each backup type. All triggers and targets win
in the full problem and no backup wins. The same description holds
with any subset of the triggers already contracted, omitting them
from the winners.

Suppose all backup types are represented in a trial sample. Write
D for the contracted triggers. The sample solution includes the
sampled active triggers and sampled targets. There are two cases.

* **An active trigger was missed.** Then u still has a missing
  coordinate after e, so one u wins. For each missed target the
  corresponding u+zᵢ also wins. Together these seeds span every
  target even before e. No missed trigger is covered before e
  since cancelling the e coordinate in the backups cancels their
  entire u part. Exactly the missed triggers fail.
* **All active triggers were sampled.** Then e and the available
  triggers already span u, so u loses and only the backups of
  missed targets win among the backup types. Before e these
  cannot recover even one missing zᵢ. Its own backup would be
  necessary, and each other missed coordinate prevents using its
  backup to cancel e. Exactly the missed targets fail.

Backups themselves always pass under the stated representation
event since each type has a sampled copy and all copies have the
same cheaper rows. Thus, until the first trial of the second kind,
each trigger disappears at its first exclusion. We need no formula
for the dynamics after that trial.

## Locating the change

Take m large, k = 32^m/4 and n = k². Preassign independent sample
tapes and imagine forcing retries. Let Eᵢ be the event that no
trigger has its first exclusion at i, even if the real procedure
has already stopped. By independence between triggers,

    Pr(Eᵢ) = (1 − q^i (1−q))^k.

At m the probability of at least one first exclusion is at most
31/128 by a union bound. For s ≥ 1 and m−s ≥ 0,

    Pr(E_{m−s}) ≤ exp(−(31/128)32^s) ≤ 128^(−s).

The event A that a backup type misses the sample in some round
through m has probability at most (m+1)(n+1)(1−q)^n = o(2^(−m)).
Use the preassigned coins for all copies. Until the change no
backup has been contracted on the good event.

Consequently with probability at least 1/2, A does not happen
and the first Eᵢ occurs at m. This event only uses trigger and
backup tapes. It is independent of the target tapes and retry
coins. For scale R = n 2^(−m) we therefore obtain

    E Bₘ ≥ R/4,                w^m E Uₘ ≥ R/4.

Indeed the trial is reached with probability 2^(−m), and the
probabilities for a target to be missed now or missed throughout
are 1−q and (1−q)^(m+1). Weighting the latter gives exactly 1−q.
In contrast E B₀ ≤ k + n(Pr(A) + Pr(E₀)) = O(k). In particular
after forcing the first m retries even the fresh count at m is
at least n(31/32)^m/4 in expectation, growing faster relative to
k than any fixed multiple of (31/16)^m.

## The two bills

Trigger contributions to the unweighted bill are at most k since
each failed trigger is contracted on retry. For the weighted fresh
bill a trigger can contribute only at zero. If excluded at zero
it fails there, since its coordinate before e cannot be recovered
from the backups, even if some types were absent.

For targets at any i < m, a necessary condition for any failure is

    A or some Eⱼ with j ≤ i.

This event is independent of the target tapes. Hence for **both**
the unweighted B bill and the weighted U bill the expected target
contribution at i is at most

    n 2^(−i) (Pr(A) + Σ_{j≤i} Pr(Eⱼ)).

For the second bill use that being fresh requires i+1 exclusions
on the target's independent tape. For i ≥ m just use n 2^(−i)
by the same cancellation, without the event condition. Summing
costs at most

    2n Pr(A) + R Σ_{s≥1} 2^s Σ_{r≥s} 128^(−r) + 2R.

Including k = o(R), each bill is at most 4R for large m. The
weighted B bill alone is at least w^m R/4, giving a ratio at
least w^m/16 as claimed.

The useful feature here is a necessary event for a late failure
that is independent of the target's own sampling history. The
general difficulty is when earlier sampling of the target changes
the contractions that make the late failure possible.

[Lean](../../LinearMatroid/BatchDelay.lean) checks the trigger
survival identity and local arithmetic, including cancellation.
The binary construction and probability bounds are written proofs.
[Enumeration](../../scripts/check_batch_delay.py) checks both cases
of the switch for every contracted trigger set and trigger/target
sample through five triggers and four targets, with all backup
types represented.
