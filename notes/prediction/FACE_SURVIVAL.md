# Can several hidden orders agree on one basis?

[The offline version](OFFLINE_SURVIVAL.md) permits revising all choices after logarithmically many draws.

Here is a decision test for expected linear comparisons. It uses a
constant number of draws from the posterior, each allowed to expose
an arbitrary subsequence of its price prefixes. **No bound on the
sizes of the gaps** is needed. An exposed prefix P requires a basis
B to fill it, meaning |B ∩ P| = r(P). We never require the different
orders to agree on the ordering of any particular pair of labels.

Minimise in strict order on n labels. All computation on priors,
matroids and hypothetical orders is free. Only comparisons of the
actual input cost anything.

## The test

Fix a rational 0 < δ ≤ 1/5. Choose p = 2^(-l) with positive integer
l so small a rate that 2p(l+1) ≤ δ/8. Put β = pδ/8. Fix k large
enough that 2(1−β²/2)^k ≤ 1/4. All are constants.

Give any prior on orders of a rank-at-least-n/5 matroid. After a
comparison experiment, keep its transcript including its coins.
Start with all bases alive. Repeat k times.

1. Draw an independent order from the posterior at that transcript.
   The player sees this entire hypothetical order.
2. Expose prefixes of this draw at **at least δn different positive
   ranks**. The player can choose the prefixes using the current draw
   and all earlier history, without seeing future draws.
3. Keep only the surviving bases filling every exposed prefix.

There is no requirement to expose the same ranks in different rounds.
One may always add the whole ground set. The hypothetical draws
convey no further information about the actual order.

**Decision theorem.** Universal Las Vegas expected linear optimisation
is equivalent to the existence of a constant C such that for every
such prior there is an experiment costing at most Cn comparisons in
expectation with probability at least 1/2 of nonempty final survival,
averaging over the transcript and the game. It suffices to ask this
at all sufficiently large sizes. In the positive direction an exact
solver makes survival certain, since every posterior order shares
the answer. The converse follows below.

## An unweighted preparation lemma

The bases filling a chain of prefixes are the bases of the direct
sum N of its slices. Equivalently they maximise the sum of the
prefix counts. Call this family a face. Its defect at a basis B is

    D_N(B) = r − r_N(B),

the minimum number of exchanges from B to the face. See the
[uniform basis bound](../rivals/FACE_BUDGET.md) for these facts and
the concentration estimate used here. A nonempty intersection of
faces is again the family of bases of a matroid. Add their exposing
scores. Since the individual maxima can be attained together,
maximising the sum attains each one. Greedy in score tiers gives
the new slices.

Fix a nonempty surviving face with m bases. Draw B uniformly from
it. A new face N leaves m' of them and put x = E D_N(B)/n.
When m' > 0 the new intersection is the face obtained by maximising
the new score on the current matroid. Its exchange distance is at
least D_N(B). Consequently for s = min(r,n−r),

    2 n² x² ≤ s ln(m/m').

If s = 0 the distance is zero on every compatible transition.

**Deterministic search.** For any public family of candidate faces,
start with all bases. As long as some face has x > β, intersect
with it. Either the process exhibits at most floor(1/(4β²))+1
incompatible members, or the final uniform law has expected defect
at most βn against **each** candidate. Indeed each compatible step
costs more than 4nβ² in log count, out of at most n ln 2. All steps
use only public data. For a family of possible price orders one may
also first fix one eligible face per order. This search can greatly
change the sampling law even if a single face contains an
exponentially small fraction of the original bases.

## Random draws and adaptive choices

Fix the posterior, writing π for one draw. Suppose every single
basis B satisfies

    E_π min_{N eligible for π} D_N(B) ≥ βn.                    (1)

At any live state, conditional on its full history, E x ≥ β for
the next chosen face. Average (1) over a fresh uniform surviving
basis. Even letting the face minimise the average cannot beat
the average of the separate minima.

Use the potential v(0) = 0 and, for m ≥ 1,

    v(m) = 1 + (1/n) Σ_{i=2}^m 1/i.

It lies between one and two when alive. For m' > 0 the potential
drop is at least ln(m/m')/(2n), since 1/i ≥ ln(i/(i−1))/2.
It therefore pays x². Emptying the intersection also pays x².
After failure stay dead with x = 0. Conditional expected potential
at a live state drops by at least β² by Jensen, hence contracts by
a factor at most 1−β²/2. This proves for arbitrary sequential choices

    Pr[still alive after k draws] ≤ 2(1−β²/2)^k.               (2)

A finite optimal strategy exists by backward induction on the set
of surviving bases. The proof also works with nonuniform draws
depending on the history whenever the same conditional bound holds.
It does not permit revising past choices after seeing future draws.

## Why a cheap experiment cannot pass on hard priors

Suppose linearity fails. Use [the paid local record](PAID_BOX.md#1-a-local-record-with-paid-calls)
with t = 1/10. On its sequence R tends to infinity, r ≥ n/5,
and any exact partial report of q bits with c comparisons and paid
requests of total size Q satisfies, in expectation,

    d E q ≤ E c / R + (1+t)d E Q,       d = t/32.               (3)

The rank bound follows from the fractional basis in the box.
Take any preparation with expected cost o(nR), including any
fixed linear budget. Call a transcript good when (1) fails.
On good transcripts choose a minimising B by free search, and
abstain elsewhere. We show good transcripts have probability o(1).

For the actual order choose in hindsight a minimising partition
for B. Let j be its number of positive-rank slices, at least δn,
and D its defect. In the [record identity](../projections/PROFILE_RECORDS.md#preparing-b-without-knowing-a-fine-partition)
exactly D partners cross boundaries. Ignore these partners. At
least j−D blocks retain an internal pair, and each such block
gives a new record. The same algorithm needs only B, independently
of the partition. Release a Bernoulli p set of its rows, solve once
and ask all one-row extensions. The expected number reported is
at least j−D−D/p. Thus conditional on a good transcript we have

    E q ≥ (δ−β−β/p)n ≥ 3δn/4.

Pay for the projection with [nested half samples](../projections/SHORT_RELEASE.md#paying-the-full-bill).
The bottom restriction has expected size at most pn and each of l
filtered requests at most 2pn. All are ordinary matroids on subsets
of the same labels. Thus E Q ≤ 2p(l+1)n ≤ δn/8, conditional on
the good transcript. The extra local comparisons cost expected
O_δ(n). Even conditional on the order, the payment and success
bounds use fresh coins. Substitution in (3) gives the claimed o(1)
probability. Hence on all but o(1) of the transcript mass, (2)
holds simultaneously for all k and all strategies. This contradicts
the proposed test and proves the decision theorem.

## What remains

A positive route is to make the posterior admit enough compatible
draws without solving it. A small incompatible tuple only refutes
the deterministic search promise. To disprove linearity using the
decision test one would need unbeatable priors for arbitrarily
large C, even against adaptive comparisons and adaptive prefix
choices. No such priors are constructed here.

[Lean](../../LinearMatroid/FaceSurvival.lean) proves the drift and
survival bound for an abstract finite averaging operator with the
stated potential inequalities. A fixed optimal policy can use the
remaining horizon as part of its state. The concentration input,
face interpretation and paid reduction are written proofs.
Run `python3 -B scripts/check_face_survival.py` for exact rational
checks on binary and Vámos instances, including optimal adaptive
selection between two allowed partitions per draw.
