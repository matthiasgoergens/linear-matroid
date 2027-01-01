# Recover only the predictions that are close enough

[Capped count correction](COUNT_CAPS.md) charges the overlap itself for whole partitions, even with arbitrarily many blocks.

[Uneven caps](LOCAL_CORE_BILL.md#caps-and-certified-mistakes) give a second
bound using the smaller of the actual error and the cap plus one
in each request, including overflow witnesses.

[A one-batch obstruction](../adaptive-tests/CAP_BARRIER.md) limits what a decoder
can learn from these reports alone, even on binary inputs.

Give any finite list of matroids on subsets of n common keys, with
one unknown strict price order. Give each request a reference basis
and a nonnegative integer cap tᵢ. Let kᵢ be its actual number of
missed winners. Return the exact optimum for every kᵢ ≤ tᵢ and
report overflow for **each** other request.

**Theorem.** For n ≥ 1 the expected number of comparisons is

    O(n log₂(2 + Q/n)),       Q = Σᵢ (1+tᵢ)².

No promise is required. In particular one can test a linear number
of unrelated candidate bases for exact optimality in expected
linear comparisons, even if all are very far from optimal.
The key distinction from [batch correction](BATCH_CORRECTION.md)
is that a very wrong guess pays only for its cap. Structural work
is free. See [sparse interpolation](../layouts/SPARSE_HISTORY.md) for an
application where we deliberately allow many overflows.

## Algorithm

Draw a fair independent bit per key, shared by all requests.
Inside each request contract unsampled reference rows and delete
unsampled outsiders. Recurse once with the same caps and sampled
references. Stop with no keys. Full samples may be redrawn.

* Propagate each sampled overflow immediately.
* On all remaining requests run **one ordinary batch correction**
  at the current size, with the original references of this call
  and fresh randomness. Return each answer or overflow according
  to its actual miss count.

Freezing some labels to reference bits cannot increase the number
of misses. Contracting rows can only remove winning outsiders,
and deleting outsiders can only restore losing rows. Thus a sampled
overflow is conclusive. Every further decision uses an exact answer.

## Why a false negative is affordable

At a call with one request of error k, its sampled error dominates
a binomial Z with k trials of probability 1/4. Indeed contract the
unsampled rows first. Sampled losing rows still lose, so there are
at least as many winning outsiders. Mark that many before looking
at the outsider coins. Retained marks still win after restriction.
This is [two-sided thinning](../sampling/SHARED_SAMPLE.md#two-independent-thinnings).

The expected contribution to the squared-error bill at this call is

    k² Pr[sampled error ≤ t] ≤ k² Pr[Z ≤ t] ≤ 28(t+1)².

For the last step let T be the trial of hit number t+1 in an
infinite sequence of independent quarter coins. On Z ≤ t, T > k.
The waiting times for the hits have mean 4 and variance 12, giving
E T² = 16(t+1)² + 12(t+1). No independence across requests is used.

At depth j the expected key count is at most n/2^j, counting full
samples as dummy levels. Conditional on the current instance, the
expected squared bill is at most 28Q by the preceding argument.
The fresh batch call and joint concavity of m log₂(2+q/m) thus
bound expected work at this level by

    O((n/2^j) (j + log₂(2+Q/n))).

Sum over j. The bound concerns comparison cost only, including when
the requests use different matroids or opposite roles for a key.

## Overflow certifies actual mistakes in both directions

At the same asymptotic cost, for **every** overflow return t+1
members of the true optimum outside its reference B and t+1 members
of B outside the true optimum. These are identities, even if the
request missed almost every winner. Run the following at the top,
after propagating witnesses instead of bare overflow flags.

At the level where the overflow was first found by an exact solve,
keep any t+1 losing rows U and any t+1 winning outsiders W.
The problem there is a single release of the original reference.
The identities themselves may be wrong in the original problem.

* Contract B − U and optimise on everything remaining. Relative
  to the release, the additional contractions preserve the losses
  in U, then restoring all outsiders preserves those losses too.
  Thus all t+1 free winners are outsiders. Releasing the contracted
  rows preserves those winners by predecessor inclusion.
* Restrict to B ∪ W and optimise. Relative to the release, deleting
  other outsiders preserves the wins in W, then releasing all
  contracted rows preserves those wins too. Hence exactly t+1
  rows lose. They still lose after restoring all outsiders.

These [two completions](../exchanges/PROFILE_BUDGET.md) have rank and corank
respectively t+1, so two [batch bases](BATCH_BASES.md) calls suffice
within the same Q budget. The returned lists need not form a legal
simultaneous exchange. Different requests for the same matroid may
certify the same labels repeatedly. Controlling that overlap would
matter for a linear comparison algorithm.

## A sufficient condition for arbitrary matroids

For one matroid supply any menu of blocks U with caps t_U and
a common reference basis B. Take Q = Σ_U (1+t_U)². Run the
algorithm on the two [cross-only lists](../cuts/CUT_LOAD.md) of every
block, in separate polarities. We know exactly which blocks
have both lists of length at most their caps, and know their
actual loads s(U) there. Include singletons with cap one and
the whole set with cap zero.

Among **all** rooted partition trees using successful blocks with
singleton leaves choose one minimising the following bill. For each
internal V put

    m(V) = s(V) + Σ_{U child of V} s(U),
    bill = Σ_V m(V) log₂(2+m(V)).

The root load is zero. Use the endpoint algorithm of CUT_LOAD
bottom up. At a leaf use its external lists and the one local key.
At an internal node both endpoint problems together need at most
the two external lists and the undecided child labels. Sort this
union. Hence exact optimisation costs in expectation at most

    O(n log₂(2+Q/n) + minimum bill).

This is an algorithm even if no interesting blocks succeed, since
the star is always available. The menu can encode exponentially
many trees. For example include two incompatible balanced splits
inside each of linearly many disjoint four-label blocks. No charge
for guessing a successful tree is needed. One may also replace
sorting by the [general solver](../general/FLOOD.md) at each node with fresh
coins and optimise the corresponding bill.

The open issue is constructing such menus cheaply with Q and best
bill both linear. A common bad reference on a uniform matroid can
already defeat this approach by the [tree lower bound](../cuts/CUT_LOAD.md#even-the-best-tree-can-be-expensive).
The test for small loads alone does not remove that obstruction.

[Lean](../../LinearMatroid/CappedBatch.lean) checks the capped second
moment by a recurrence summing over all quarter-coin tapes. The
sampling, algorithm and menu arguments are written proofs. The
[test](../../scripts/check_capped_batch.py) exercises the shared recursion with
direct scans in place of ordinary batch correction.
