# Near independence makes tight interval endpoints rare

[Fitting overlapping cutoffs](BLOCK_FIT.md) solves the decoding problem below and gives a quantitative expected linear comparison result with repair.

Consider the [near-independent case](PRICE_SWITCH.md). A useful
obstruction to hardness holds for **any matroid**, even one with
no interval presentation. In a public layout of the labels, say
a rejection y is explained by an interval I containing y if the
greedy winners in I before y already number r(I). Use a strict
cheapest-first order. Such an interval witnesses rejection by
itself, and the witness may be picked in hindsight.

Suppose a sequence of priors has the following properties.

* Every membership probability pᵢ of the optimum G lies in
  [δ,1−δ] for a fixed δ > 0.
* The total correlation Δ = Σ h₂(pᵢ) − H(G) is o(n) bits.
* Every expected O(n)-comparison experiment reveals o(n) bits about G.

Then **only o(n) expected rejections have any interval explanation**.
This holds for a fixed number of layouts, even chosen after O(n)
expected comparisons. It also holds in the reversed dual. In
particular the near-independent case of the hard priors from
[outside answers](../prediction/OUTSIDE_ANSWER.md) cannot have
interval explanations on a positive fraction of their uncertain
labels, by the extension below.

In the other direction we get an actual linear-comparison predictor
on a single interval presentation and a random projection theorem
for several layouts. A counterexample shows why the marginal
condition matters for projections.

## Count endpoints instead of intervals

Let T be any side information. Fix the layout given T. Write

    D = Δ + I(G;T).

This is the mean divergence in bits of the conditional law of G
from independent bits of rates pᵢ. Call I tight when |G ∩ I| = r(I).
For any integer k ≥ 1 the expected number of **distinct right
endpoints** of tight intervals of length at least k is at most

    Cδ n/√k + √(n k D / 2).                                   (1)

The same holds on the left by reversing the layout.

Indeed fix the right endpoint j. Read the membership bits in layout
order up to position j−k. If any such interval ending at j is tight,
the last k bits through j must sum to **one specified value**, namely

    min_{a ≤ j−k+1} (r([a,j]) − |G ∩ [a,j−k]|).

This follows because every inequality holds. There is no union
bound over the choices of a. Under product coins a specified sum
has probability at most Cδ/√k. For completeness, integrate the
characteristic function times the conjugate target phase on
[−π,π] with normalised measure. Each factor has squared modulus
1−4p(1−p)sin²(t/2), so the modulus of the product is bounded
by exp(−2kδ(1−δ)t²/π²). Integrating gives the claim.

By Pinsker, twice the squared positive excess of the conditional
event probability over this atom bound is at most the conditional
divergence of the k bits in bits. Average over histories. By the
chain rule the sum of these mean divergences is at most kD, since
each single-bit divergence occurs in at most k windows. Cauchy
gives (1). The proof works unchanged for any feasible upper quotas
on any subfamily of intervals, omitting endpoints without a row.

For lengths below k ignore rows with quota at least their length,
which cannot explain any rejection or forbid a swap. For each
remaining interval the product law violates its quota with probability
at least δ^k by including everything. Pinsker and the same window
count give at most

    k² D / (2 δ^(2k))                                         (2)

such rows in expectation. Indeed a position occurs in at most k²
short intervals and the actual law violates none.

When D = o(n), first take n large at fixed k, then k large.
Equations (1) and (2) give o(n) expected marked endpoints of all
nontrivial tight intervals. Even the **entropy of the entire tight
pattern** conditional on T is o(n). Mark the prefix boundaries just
before and just after these intervals. Their indicator string costs
o(n) bits by entropy subadditivity and concavity. Given s marked
boundaries, the prefix counts there form a nondecreasing sequence
in [0,n] with at most binom(n+s,s) choices. This costs o(n) in
expectation by the binomial bound and concavity, or by separating
s ≤ εn from its vanishing-probability complement. Counts at those
boundaries recover every tight row by subtraction. Trivial quotas
are ignored throughout.

## A linear comparison test

Split the layout into consecutive blocks of a fixed size b, with
a possible shorter last block. Sort each block by the actual keys.
Include these comparisons in T, without changing the chosen layout.
At most o(n) labels in expectation lie in blocks cut by a marked
boundary, since b is fixed. On every other block any interval
explaining a rejection contains the entire block. Consequently
every such rejection comes **after the last block winner**.

Given T the expected trailing run of zeros per block under product
coins is at most 1/δ. Under the actual posterior the expected total
is at most

    ceil(n/b)/δ + b √(ceil(n/b) D / 2),

by Pinsker on each block and the chain rule (the sum of marginal
block divergences is at most the joint divergence). For any fixed
b the extra term is o(n). Let b grow after taking the limit. This
proves the obstruction. One cannot simply supply the layout as
hidden advice here, since the algorithm needs it to sort the blocks.

## Removing the marginal assumption for explanations

Fix any δ in (0,1/2) and keep just the labels C with pᵢ in
[δ,1−δ]. The following stronger statement needs no bound on other
marginals. Under the last two hypotheses, only o(n) expected
**labels in C** can be explained by intervals of the original
layout. Indeed sort blocks in the induced layout on C, using
no exterior advice. Now condition also on G outside C. Subtract
the known exterior counts from every interval quota and intersect
the intervals with C, merging duplicates by minimum. These remain
intervals and feasible quotas. By the divergence chain rule the
mean conditional divergence on C is at most D. Any original
explanation of a rejection in C still gives a tight nontrivial
interval containing it, with all its C winners earlier. The same
proof applies, using n as an upper bound on |C|.

Thus the [outside-answer record](../prediction/OUTSIDE_ANSWER.md)
has a linear uncertain population to which the obstruction applies
if Δ = o(n). The assertion concerns that population. For a matroid
given by upper quotas on intervals in a bounded number of layouts,
every rejection violates some quota when adjoined to earlier
winners, hence has an explanation. Its expected number of uncertain
rejections is at least δ|C|, ruling out such a record.

## Prediction without assuming comparisons are uninformative

For a single layout presenting the matroid, sort the same blocks
of C and take the cheapest round(Σ pᵢ) labels in each block. Guess
the majority elsewhere. Apply the endpoint lemma **before** the
block comparisons, conditioning only on exterior memberships.
Every uncut block has the winners first. Under product coins the
expected count error there, bounded by counting all blocks without
conditioning on being uncut, is at most √b/2 + 1 per block.
Pinsker adds at most b √(ceil(n/b) Δ / 2) in total. The cut blocks
cost o(n) for fixed b,δ. Thus for every desired constant error
fraction choose δ small then b large. For sufficiently small Δ/n
and sufficiently large n this achieves that fraction in expected
Hamming error with O(n) comparisons. This is a prior-dependent
predictor. The [exact interval algorithm](../trees/RANGE_RELEASE.md)
applies without a prior.

## Several layouts leave little answer entropy

Here is a stronger transcript guarantee for a fixed number d of
layouts. For each fixed δ sort the blocks on C in every layout.
For analysis only, send the position of the **last winner** in
each sorted block, using zero for none. Mark as losers all labels
strictly after that position in at least one layout. This never
marks a winner. Every explained loser in C is marked unless a
boundary cuts its block in a witnessing layout. Apply the endpoint
bound before sorting. If u is the expected number of unexplained
losers in C, the expected number of extra losers to specify there
is at most u + o(n), for fixed b,δ,d and Δ = o(n).

In particular if u = o(n), the comparison transcript T satisfies

    H(G | T) ≤ n h₂(δ) + d ceil(n/b) log₂(b+1) + o(n).          (3)

The first term sends the exterior of C by marginal entropy and
the last sends the exception mask by subadditivity. No independence
after sorting is assumed. For a presentation by d layouts, u = 0,
so for every fixed ε > 0 an O_ε,d(n) comparison experiment leaves
at most εn bits for all sufficiently large n. A small conditional
entropy alone does not identify the answer with few more comparisons.
More generally if the marginal band contains everything, (3) with
the first term omitted applies to **any** matroid with o(n)
unexplained rejections. The orders may be prepared adaptively if
the preparation itself reveals only o(n) bits about G.

## Guessing the exterior in several layouts

Suppose the matroid has upper quotas on intervals in a bounded
number of layouts. This includes a bounded number of laminar
families by listing leaves depth first. Take any fixed cut A,B.
Use the [context transfer algorithm](CONTEXT_TRANSFER.md), projecting
onto A by contracting independent coins on B at the correct rates
and deleting the other B labels. Solve A in its actual order and
then solve B with those A winners contracted and the other A
labels deleted.

If Δ = o(n) and all pᵢ lie in [δ,1−δ], the expected number of
errors is o(n). Indeed, given the real A winners Y, the tight
patterns on all layouts specify every feasible swap of a winner
in Y for an A loser. A swap is blocked exactly when a tight row
contains the loser and omits the winner. Requiring the winner
first on all feasible swaps certifies Y in the true projection.
Thus in the context bound the certificate leakage is at most the
o(n) entropy just proved, and the exterior deficit is at most Δ.

For unrestricted marginals, guess the majority outside C and force
these guesses first. This variant has error at most 4δn + o(n)
for each fixed δ. To justify it, first imagine forcing the **true**
exterior of C. Apply the preceding proof conditionally, using
original pᵢ for the coins on C, with quotas adjusted as before.
The actual projected problem is a matroid minor, and the mean
divergence to those coins is bounded by Δ by the chain rule.
The coupling proof of context transfer uses only this divergence
plus the certificate leakage, so Cauchy gives o(n) average error.
Changing the forced exterior to the guesses can affect both solves.
Use the same coins. If e guesses were wrong, the first answer moves
by at most e by Hamming sensitivity. The second answer moves by at
most 2e from the guesses and the first answer together. Including
the e wrong guesses gives **4δn + o(n)** overall. Neither this
argument nor the unmodified projection bounds the cost of solving
the two minors.

## Why the nearly certain labels matter

Take 2h labels on B and one parallel copy of each on A. Add 2h
singletons on A. Truncate this partition matroid to rank 3h. Even
one layout suffices, with parallel pairs adjacent. Choose a uniform
h-subset Z of B. Put Z first, then its copies, then all singletons,
then everything else. The answer consists of Z and the singletons.
Only B is uncertain and Δ = 2h − log₂ binom(2h,h) = O(log h).

Project using a fresh R on B. Write s = |R| and z = |R ∩ Z|.
Exactly h−z early copies win, since s+h−z ≤ 2h. Then exactly
3h−s−(h−z) singletons win. The error on A is s+h−2z = |R △ Z|,
attaining the full Hamming sensitivity. Its expectation is h even
for **any** guess R independent of Z, including a fresh draw from
the exact exterior law. The internal A order encodes Z perfectly.
Fixing the certain labels first avoids the problem.

[Lean](../../LinearMatroid/TightQuota.lean) checks the window
congestion, squared-excess summation, block decoding rule and copy-count arithmetic
over rational or integer data. The entropy and matroid arguments
are written proofs.
