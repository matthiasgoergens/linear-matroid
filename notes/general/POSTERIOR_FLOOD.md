# Spend more probes when the answers suggest a large counter

[Sequential probes](LATE_FLOOD.md) give a different obstruction
in many passes. An early failure must often be predictable from
threshold tests on later outsiders that become resolved.

There is an adaptive alternative to the public weights in
[unseen winners](UNSEEN_FLOOD.md). Watch the posterior mean of
each hidden counter **throughout** a pass. Whenever it crosses
another power of two, buy more probes on that label. The total
expected surcharge is small even if the replies change which
labels look expensive.

This gives a quantitative obstruction to improving the general
bound. Put H = 1 + log* n, c = ⌈log₂(16H)⌉ and q = ⌊√c⌋.
If expected O(n H c² / log₂ c) comparisons do not suffice in
general, there are [record priors](../rivals/HARD_SPLITS.md) on which a
single prediction traversal has the following property.

* In some pass, summed over the nodes, **Ω(n) expected admissions**
  are still ambiguous on labels where such an admission has public
  conditional probability between H^(−4) and 2^(−q).
* Even given the admission, the local basis, trigger header,
  geometric exceptions and preceding decoding answers, their
  shorter counters (with a direction bit) have more than q bits of conditional entropy
  on average in the sense made precise below. The public probes
  have already allowed for any large posterior mean.
* In expectation Ω(n) of these admissions actually have **both**
  counters large. Each brings at least 2^q times the public mean
  number of new winners, and follows at least 2^q earlier ambiguous
  encounters with this outsider.
* A stronger necessary condition sums the excess bits with a
  geometric discount. No descendant is assumed to attain the
  record rate.

This is a distributional test. Its failure on every candidate
sequence would save a factor of order log c. We do not know
whether the displayed obstruction can occur on a record.

## 1. Probe until all posterior budgets are met

Use the [interval traversal](AMBIGUOUS_FLOOD.md) including both
forecasts on outsiders and separate geometric messages. Fix the
deterministic walk with immediate marking in [unseen winners](UNSEEN_FLOOD.md).
Its k_y counts newly seen winners at admission, with zero on
triggers, terminals and winners. It is a fixed variable given
the input and node, with Σ k_y ≤ m at size m. It is independent
of the choice of intervals used to implement the walk in the
sense that changing those intervals leaves its value unchanged.

Take a known order prior. Use one record population per pass as
in [FLOOD §4](FLOOD.md#4-algorithm-and-charges). Set B = 2^28.
In every pass at each node start with d_y = 0 for every label.
Run both forecast searches with reward exponent B q² and c extra
probes per search. Then repeat the following rule.

1. Given the entire public history, compute a_y = E[k_y | history]
   for all labels. If a_y < 2^d_y for all y, end this pass here.
2. For any violating label, let j = d_y and increase d_y by one.
   Run its two searches again, now with reward exponent B q and
   c+j+1 extra probes each. Return to step 1.

The reward exponent b with l extra probes means b+l weighted
median probes followed by the [row update](../prices/SHARED_PRICES.md)
with factor 2^b added to each surviving copy. Retain the same
forecasts for all repeats of that pass at this node. The interval
uses every comparison so far. Only search operations consume
comparisons. For rational priors one can compute the posterior and population
by exhaustive enumeration. For real record priors use nonuniform
finite comparison trees, fixing all branch decisions in advance. On a zero-probability history take
a_y = 0 and arbitrary fallback forecasts. There are finitely
many repeats even pathwise since k_y ≤ m.

**Cost.** Conditional on entry to a pass, the chance that y ever
receives repeat j is at most E[k_y | entry]/2^j. Sum the masses
of the disjoint first crossing histories, each times 2^j, and
charge to their unnormalised expected k_y. Summing over labels
gives at most m/2^j expected repeats at level j. Thus the cost
including the initial searches is O(mc) in expectation. This
uses the entire posterior, so replies on other labels can trigger
a repeat. Re-evaluating the condition on all labels is free.

Write w_y = q+d_y at exit. Each label with either forecast still
unresolved has earned at least B q w_y bits of log mass for the
true record. Indeed that same forecast survived every preceding
search here. Per label the log growth of the whole population is
at most 8·2^(−c) by summing the geometric extra-probe allowances,
even without averaging.

## 2. Count only unpredictable positive tokens

Fix a node and the public history at the end of pass i. Use these
intervals to decode the hidden plan for pass i+1. On each outsider's
first ambiguous encounter, send a sign bit saying whether it will
have an ambiguous yes. If positive, let j be the encounter number
of that yes among ambiguous questions. Send the shorter counter
M_y = min(k_y, j−1) and a direction flag (break ties in favour of
k_y). The receiver uses either the unseen count or the encounter
number, as in the two earlier decoders. Use the conditional law
of the pair given that yes, the public history and the hidden information
already read in this node. This information includes the local
basis, header, geometric message and earlier tokens. Branching
the population by the exact conditional probabilities charges
negative log mass directly, without rounding to integer lengths.
Use the same public history at every branch, conditioning further
only on the indicated local data. No token is needed in the
absence of an ambiguous encounter.

Still conditional on the public history, write

* u_y for the probability of an unresolved label,
* p_y for the probability of a positive token,
* h_y for the conditional entropy of the pair given a positive token
  and the preceding hidden data, averaged over those data under
  the positive event. Set h_y = 0 at p_y = 0.

The [ambiguity test](AMBIGUOUS_FLOOD.md#the-interval-decoder)
shows that even the sign bit is needed with probability at most
u_y, and p_y ≤ u_y. For p_y > 0 the conditional mean of k_y
given the positive event is at most a_y/p_y. Use M_y ≤ k_y. Dropping the
preceding data, allowing one bit for direction and comparing to
a geometric code of the same mean gives

    h_y ≤ 1 + log₂(e (1 + a_y/p_y)) ≤ d_y + 4 + log₂(1/p_y).

Define the conditional excess

    e_y = p_y (h_y − d_y − 4 − q)₊.

The expected message length for y is at most

    u_y + p_y h_y ≤ 4 w_y u_y + e_y,
    e_y ≤ p_y (log₂(1/p_y) − q)₊.                         (1)

Here w_y ≥ 2. In particular, concentration of a very long token
at one value given the earlier data costs nothing in h_y. A high
mean alone is also harmless. For positive excess the conditional
mean on admission must exceed 2^(q+d_y+3)/e − 1, even though the
public mean is below 2^d_y.

In fact let t_y be the conditional probability of a positive
token with M_y ≥ 2^(d_y+q). Both counters must then be large.
By the mean bound t_y ≤ 2^(−q). Encode the direction and the
tail event in two bits. Off the tail use d_y+q bits. On the
tail the geometric estimate is at most d_y+3+log₂(1/t_y)
since the conditional mean there is at most a_y/t_y. Thus

    p_y h_y ≤ p_y (2+d_y+q) + t_y (3 + log₂(1/t_y) − q),
    e_y ≤ t_y log₂(1/t_y).                                    (2)

For the last step use q ≥ 2 and t_y ≤ p_y. All zero-mass terms
are interpreted by continuity.

## 3. Discount the preceding passes

Take K = ⌈log_q(2^26 H)⌉ and use the same deterministic cutoff
throughout, sufficiently large that E T ≤ n/2^24 and E Z ≤ n
for the skips and geometric exceptions T and header and geometric
length Z in [interval decoding](AMBIGUOUS_FLOOD.md#quantitative-bound).
The cutoff exists by the geometric sums there. Let J count bit
patches and V be total nonleaf volume, V ≤ 4Hn.

For pass i ≥ 1 let Rᵢ be the expected sum of w_y/q over unresolved
labels across all nodes. Put R₀ = 4Hn. Let Dᵢ be the expected sum
of e_y at the end of pass i, and D₀ = 0. There is no fictitious
posterior requirement before pass one. Its initial reverse
tokens can simply use one sign bit and unary k_y with a terminator
on positive answers, costing at most 3V bits by disjointness.

For i = 0,…,K−1 the true record argument gives

    B q² Rᵢ₊₁ ≤ 8n + c E J + 4q Rᵢ + Dᵢ.                  (3)

Indeed the initial mask costs n, headers and exceptions at most n
in expectation, and the patches cost cJ + 2·2^(−c)V. Population
growth is at most 8·2^(−c)V. Apply (1) conditional on the exit
history of each pass at its node and sum by the tower law. The
true record inequality itself holds on every traversal. This
does not condition an earlier sample on the eventual traversal.

Write ρ = 1/q and D = Σ_{i=0}^{K−1} ρ^(K−1−i) Dᵢ. Iterating (3)
using 4/(Bq) ≤ ρ gives

    R_K ≤ n/2^24 + (16n + 2c E J + D)/(B q²).

As usual E J ≤ 2(R_K + E T) and the expected number of misses is
at most R_K + E T. Since c ≤ 4q², **D ≤ cn implies expected misses
below n/2^16**, including all geometric and trigger costs. The
prediction costs expected O(n H c² / log₂ c) under the prior.

## 4. Why a single traversal suffices on a record

Use the record maximising distributional cost divided by W among
matroids up to a size ceiling, as in [decision prices](../entropy/DECISION_PRICE.md).
Write R for that maximum. Its n-label instance costs RW ≥ Rn
and the ceiling solver costs at most 9R per label on every order.
With D ≤ cn use [square repair](../repair/SQUARE_REPAIR.md) once at
sampling rate 1/128. The prediction has the right cardinality,
so its expected Hamming error is at most n/2^15. Expected total
child size is at most

    2n/128 + 256n/2^15 = 3n/128.

Pay the ceiling solver on each child. Since 9·3/128 < 1 the
remaining costs force R = O(H c² / log₂ c). No recursive
hypothesis on D was used.

If the stated faster bound fails, take size ceilings with
unbounded ratio of R to the target per-label rate at the ceiling.
Such ceilings exist by finite minimax and W ≤ 9n. The record
sizes tend to infinity and the target rate there is at most a
constant times the rate at the ceiling. Hence D > cn eventually
along a subsequence. Since the discount weights sum to at most
two, some Dᵢ exceeds cn/2. In (2) the terms with t_y < H^(−4)
contribute at most 4Hn · H^(−4) · 4 log₂ H = o(n) in total,
by monotonicity of p log₂(1/p) in this range. All remaining
positive terms have p_y < 2^(−q) and cost at most 4c t_y.
They therefore account for Ω(n) expected positive tokens in
the tail on labels with positive excess. On those labels
H^(−4) ≤ t_y ≤ p_y < 2^(−q) by (1). On each tail outcome
k_y and j−1 are both at least 2^(d_y+q), while a_y < 2^d_y.
Within each node these admissions take disjoint new winners.
This also forces Ω(n 2^q) expected winner occurrences across
the traversal at this pass, counting repeated labels at different
nodes separately.

[Lean](../../LinearMatroid/PosteriorFlood.lean) checks the finite
first-crossing budget, the rare-event inequality and a discounted
recurrence over rationals, plus the final error and repair
budgets after integer scaling. The stochastic interpretation, entropy,
comparison algorithm and minimax argument are written proofs.
