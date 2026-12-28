# One sample per row buys a guarantee on fresh comparisons

A [biased cover](TICKET_COVER.md) can choose which keys to suspend
even when each row has a distribution of possible tests. Testing a
row a second time can reveal an entirely different neighbourhood.
The suspension works on average for these fresh tests too. This
removes the recursive transversal solve from the
[blocker menu](BLOCKER_MENU.md), including when the good rows have
an allowance of cheaper neighbours.

## A random family of tests

Use n key labels and m row slots. In each slot independently draw
a threshold label and a set of keys, from any public joint law for
that slot. Call the cheaper keys in the set its active mask Aᵢ.
Use fixed tie breaks. The active mask is hidden. We can generate
the proposal without knowing which comparisons will succeed.
In particular membership of different keys in Aᵢ can be arbitrarily
dependent. All expectations are on a fixed input order.

For any suspension S of keys, let

    L(S) = Σᵢ Pr[Aᵢ ⊈ S].

This measures failure on independent fresh tests. Fix an integer
j ≥ 1. In expected O(n+m) comparisons, uniformly in j, we can
return K satisfying

    j E|K| ≤ min_S (j|S| + L(S)),
    E L(K) ≤ (j+1) E|K|.

Thus the expected penalised loss is at most 2+1/j times optimum.
Neither the loss nor the minimizing suspension needs to be computed.
For example sample m times from an exponentially large weighted list
of fundamental cocircuit tests from unrelated bases. The loss divided
by m is the probability that a fresh test still has an improvement.

A stronger **local guarantee** holds for every hidden H fixed before
sampling. Write A'ᵢ for an independent copy.

    Σᵢ Pr[A'ᵢ ⊆ H and A'ᵢ ⊈ K] ≤ (j+1) E|H ∩ K|.              (1)

One corrupt key appearing in every test is charged at most j+1
times. A key that never gets suspended incurs no charge.

## Proof by exchanging two masks

Make one row vertex per sampled test, joined to its active keys.
Run the ticket scan with one ticket per row and j per key. Return
the victim keys K. Let R be the victim rows. The scan needs only
the proposals. All edges have a maximum-ticket endpoint, giving
the linear comparison bound even for unbounded j.

The probabilities of key-to-row victim events give a fractional
matching with capacity one per row and j per key by
[ticket balance](TICKET_COVER.md#balanced-payments). Its expected
total mass is E|R| = j E|K|. For fixed S, charge edges touching
S there, and the rest to rows with Aᵢ ⊈ S. This proves the first
bound. For the second take H to be all keys in (1).

Fix the visit order and all tests except row i. Compare the actual
scan with a scan disabling i. The latter keeps a superset of the
actual kept keys. Indeed at every step the actual scan has weakly
more live rows and weakly fewer live keys. A row pivot deletes keys,
a key pivot deletes rows, and the two inclusions propagate together.
A key kept by the actual scan must therefore also be kept by the
disabled scan.

If a fresh A'ᵢ hits an actual kept key, it hits a key kept with i
disabled. Run the scan with A'ᵢ in place of Aᵢ. Row i must now
either be a victim or take at least one victim. Otherwise erasing
it would not affect any other pivot, contradicting independence
of the kept set. If A'ᵢ ⊆ H, that interaction must involve H.

The replaced scan has exactly the original law, separately for
each i. We can therefore sum the bounds using one common scan.
The expected number of rows killed by keys of H is j E|H ∩ K|
by balance. Rows taking a victim in H number at most |H ∩ K|
pointwise. This proves (1). We do not assume that K is independent
of the original masks or that we can identify the first pivot
responsible for each victim.

## Leave some competitors in every row

Fix a threshold and neighbourhood in each row and write Pᵢ for
its actual cheaper neighbours. Let H be an unknown set of keys.
For an arbitrary integer allowance dᵢ ≥ 0, put Dᵢ = dᵢ+1 and
sample each incidence independently with probability 1/(2Dᵢ).

For rows with |Pᵢ − H| ≤ dᵢ call a row missed if |Pᵢ − K| > dᵢ.
In a missed row some surviving neighbour lies in H. Conditional on
K, a fresh draw hits that specific neighbour and avoids all at most
dᵢ neighbours outside H with probability at least 1/(4Dᵢ), by
independence and the union bound. Hence

    E Σ_{missed i} 1/Dᵢ ≤ 4(j+1) E|H ∩ K|,      E|K| ≤ m/j.

If we allow 2dᵢ+1 survivors, the expected number of misses is at
most 6(j+1) E|H ∩ K| **independently of all the allowances**.
Indeed on failure at least Dᵢ surviving neighbours lie in H.
A fresh draw hits one with probability at least 1−exp(−1/2) > 1/3,
independently of avoiding the neighbours outside H.

These bounds concern the original full neighbourhoods, including
unsampled incidences. They do not require a list of the good rows.
The stronger one-sided event in (1) is useful here since other rows
can have arbitrarily many surviving competitors.

## Consequence for matroid optimisation

In steps 3 and 4 of [the menu reduction](BLOCKER_MENU.md#3-remove-hidden-blockers-with-one-solve)
the selected plan has m ≤ n = 2q distinct targets with known
complements of flats. In expectation at least αq/2 targets have
fewer than d cheaper competitors after an unknown suspension H of
size at most ηn. On bad preparations use H empty and count no
targets. Fix these witnesses before sampling. Step 2 permits any
fixed η > 0 after d has been chosen.

Apply the preceding construction with Dᵢ = d. Take j large enough
that 2/j ≤ α/(16·97^d), then choose η ≤ α/(64d(j+1)).
At most αq/8 good targets are missed in expectation, and
E|K| ≤ 2q/j. Suspend K and perform d rounds of simultaneous minima
in the original rows, suspending the distinct nominees after each
round. Every nonmissed good target is in K or has now been nominated,
since each failed round removes a cheaper competitor.

If a round has w distinct nominees after h earlier nominations,
its independent predictions score at least w − 96h − 96|K|.
Indeed they all win after the suspensions by the flat test, and
restoring h+|K| labels displaces at most that many winners. Choose
the round maximizing z = w − 96h. From h' ≤ 97h+z the final h
is at most (97^d−1)z/96. Consequently

    E h ≥ 3αq/8 − 2q/j ≥ αq/4,
    E score ≥ 24αq/(97^d−1) − 192q/j ≥ αq/97^d.

This gives the [noisy predictor](NOISY.md) in expected linear
comparisons with no recursive auxiliary calls. The general task of
preparing a suitable menu is open. This argument needs the proposed
targets for the allowance test. It does not replace the
[hidden-target transversal lemma](TRANSVERSAL_NOMINATION.md).

## Checks

[MaskCover.lean](../../LinearMatroid/MaskCover.lean) proves the coupled
live-set invariant, independence of the disabled scan from its row,
the fresh-test implication, and payment arithmetic. The averaging,
sampling probabilities and matroid application are written arguments.
[The exact checker](../../scripts/check_mask_cover.py) enumerates two rows on three
keys with two equiprobable alternatives per row, all hidden subsets
and ticket ratios one and two. It computes fresh loss against each
output using the entire law.
