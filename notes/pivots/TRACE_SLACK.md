# A nearly inverse-rate bound for the slack of a real prefix

[Hindsight slack](HINDSIGHT_SLACK.md) bounds the expected sum of worst prefix slacks, with one cut chosen in hindsight per block.

[Repeating balanced splits](SPLIT_CREDIT.md) uses local comparisons in each child to restore the prefix bound, with additive loss across levels.

On a [local record](../prediction/LOCAL_RECORD.md) let R be the reciprocal
comparison price, G the minimum basis and p its vector of membership
probabilities. Put f(A) = r(A) − p(A). A fixed pivot gives a random
prefix X of all its cheaper labels. How tightly does this prefix
fit **the original marginals**, before we know the pivot's position?

The [previous bound](SLACK_CODE.md#remaining-gap) was O(n/√R).
For R ≥ 2 we get

    E f(X) = O(n log²(2R) / R).                                  (1)

The same holds for the first j labels at **any prescribed rank** j.
Constants are uniform in the pivot and j. This bounds the maximum
of the expectations, not the expectation of the maximum. More
generally, for a pivot chosen after P expected comparisons add
O(√(nP/R)) to (1).

For fixed pivots there is also a sublinear comparison algorithm
under this prior. Compare the pivot to t random labels and guess
the rest by posterior majority. Expected Hamming error is at most

    O(n² log²(2R) / (Rt)),        1 ≤ t ≤ n.                     (2)

For example O(n log(2R)/√R) comparisons suffice to get at most that
order of expected error. A guessed prefix can be used for a real
split. Stably placing its labels first changes at most twice the
number of mistakes in the greedy answer, by moving the misplaced
labels one at a time. The estimate alone does not pay for repeated
splits on new priors.

## Predict a missing comparison from a sample

Suppose a public comparison transcript has already been prepared
and now each bit of X can be read with at most one comparison.
The pivot may be chosen using this preparation. Write s = E f(X).
Here f always uses the **unconditional** membership probabilities.
For a uniform sample of t distinct labels, let q be the vector
of conditional probabilities of X after observing their bits and
the preparation. We claim

    E Σ qᵢ(1−qᵢ) ≤ E Σ min(qᵢ,1−qᵢ) ≤ C n (s+n/R²)/(t+1).       (3)

We use the [shattering bound](SLACK_CODE.md#all-low-slack-families-in-all-intervals)
on the whole ground set. For every u, the family f(A) ≤ u has
shattered dimension at most C(u+n/R²). Indeed choose the small-block
limit b a sufficiently high fixed power of R that b^(−2γ) ≤ R^(−2).
The [general comparison bound](../general/FUTURE_TREES.md) gives
A(b) = o(R), so the hypothesis holds for large R. Bounded R is
absorbed in the constants. The conclusion applies to every trace on
a subset of labels, since tracing cannot increase shattered dimension.

Take an unordered sample U of t+1 labels and hide one uniformly.
Conditional on U and preparation, let w(z) be the probability of
trace z on U. Summed over choices of hidden coordinate the optimal
error probability is

    Σ_{cube edges zy} min(w(z),w(y)).

Each edge is an ambiguous pair after hiding the coordinate where
its endpoints differ. For any family F of cube vertices the number
of induced edges is at most its shattered dimension times |F|.
To see this, slice by one bit into families A,B. Replace them by
their union and intersection. The number of internal edges cannot
decrease, and the edges between slices number |A ∩ B|. The union
has dimension at most the old bound and any set shattered by the
intersection can be enlarged by the slicing coordinate. Induction
on dimension of the ambient cube proves the count.

At height h > 0 take F = {z : w(z) ≥ h}. One needs a bound using
the **average** slack, not the worst slack of a point in F. Give
each positive-mass trace z the minimum slack u(z) of a full extension.
Every subset B of F has at most

    Σ_{z in B} C(u(z)+n/R²)

edges up to a universal factor, as follows. A bound on initial segments sorted by cost alone
would not justify this. We use coordinate compression.

Pair vertices in the first coordinate, moving the lower cost of
each pair to bit zero, with absent vertices of infinite cost.
Recurse separately on the two slices for the remaining coordinates.
This is the [shattered support code](SLACK_CODE.md#compress-simultaneously-at-every-price)
on the trace cube. Each resulting word has weight ≤ C(u(z)+n/R²)
for its original z. To count edges, compress **simultaneously on the
whole cube one coordinate at a time**, always moving the lower cost
to zero. This performs exactly the same recursion, since later
coordinate operations preserve earlier slice indices. At each step
the finite support undergoes the union/intersection operation, so
the number of edges cannot decrease. The final edges are at most
the sum of word weights by counting each at its endpoint with a one.
This proves the weighted statement for any chosen B (use a finite
sentinel above every present cost in the code).

Integrate this count for F over h. The left gives the weighted
edge sum and the right is at most C(E[f(X) | U,preparation]+n/R²).
Divide by t+1 and average. Predicting a uniform remaining label after
t reveals has the same law as hiding one in U, so multiplying by n−t
proves (3). At t=n there is nothing to predict. All orders of exposure
and coins used below are independent of the input.

## Charge movement in doubling batches

For a genuine prefix, greedy takes r(X) of its labels. Hence

    s = E ⟨G−p, 1_X⟩.

Take one uniform random permutation of the labels. Include the
permutation in the initial transcript. After preparation reveal
t₀ = ⌈n/R⌉ bits, then double the number seen until reaching n.
Write pᵢ,qᵢ for the two vectors of conditional means of G and 1_X
after batch i. At the last batch q is the actual indicator. The
expected inner product telescopes into

    E ⟨p₀−p,q₀⟩ + Σ_{i≥1} E ⟨pᵢ−pᵢ₋₁,qᵢ−qᵢ₋₁⟩.

The cross terms vanish by conditioning on the previous transcript.
The [posterior price](../prediction/LOCAL_RECORD.md) bounds total
expected squared movement of p through t reveals by O((P+t)/R).
For P > 0 start instead at t₀ = min(n,⌈max(P,n/R)⌉). This makes
the first term O(√(nP/R)+n/R), using R = O(log(2n)) by sorting.
At each subsequent batch with t previous reveals the squared
movement of p is O(t/R). The expected squared movement of q is
at most its remaining total variance, O(n(s+n/R²)/t) by (3).
Cauchy–Schwarz and summing O(log(2R)) batches give

    s ≤ O(√(nP/R) + n/R + log(2R) √(n(s+n/R²)/R)).

Absorb half of s by the arithmetic-geometric mean inequality.
This proves (1) and its adaptive version. For P=0, (3) now gives (2).

## A prescribed order statistic

For large R draw m = ⌈R⁴⌉ independent uniform label IDs with
replacement and sort them by comparisons. For 0 < j < n take the
sample at index ⌈mj/n⌉. Its expected absolute deviation in rank
from j is O(n/√m+1) on every order. For example generate each
rank as ⌈nU⌉ with U uniform on the unit interval. The i-th uniform
order statistic has mean i/(m+1) and variance at most 1/(4(m+2))
by integrating its binomial tail. The two prefixes therefore differ
by O(n/R²+1) labels in expectation. Adding or removing one label
changes f by at most one. The preparation cost O(m log(2m)) gives
√(nP/R) = O(n/R) since R = O(log(2n)). Apply the adaptive estimate.
The endpoint ranks have zero slack.

## A fixed partition requiring no preparation comparisons

Choose k−1 prescribed cuts making k nearly equal parts. Draw one
**independent** order from the prior and use its parts as an ordered
partition. The sum of f over the boundaries has expectation
O(kn log²(2R)/R) by (1). We can instead fix a partition minimising
the sum without reading any keys. For each part take the ordinary
minor contracting all previous parts and restricting to this one.
Solve the k minors on the actual weights and join their answers Y.
Then under the original prior,

    E |G △ Y| ≤ 2 Σ_{A boundary} f(A) = O(kn log²(2R)/R),

where the sum means one term f(A) per cumulative prefix A. Indeed
for a part between prefixes P and Q the [slice inequality](../prediction/LOCAL_RECORD.md)
bounds missing bits by r(P)−|G ∩ P| and extra bits by r(Q)−|G ∩ Q|.
Take expectations and sum. Empty and full prefixes have zero slack.
For example k = ⌊R/log³(2R)⌋ for large R leaves o(n) expected errors.
The older single-cut estimate would only guarantee this for k=o(√R).

The local charge gives more. Let Dᵢ be the difference between the
record allowance d·size + η·variance and the best priced prediction
cost on slice i with its induced order prior. The fixed partition
has Σ Dᵢ ≤ (1+η) E |G △ Y| by [compression](../prediction/LOCAL_RECORD.md#charge-a-compression)
with no comparisons or dropped labels. Thus most of the labels
are in smaller instances nearly attaining the same record allowance.
That is also the limitation. The slice solves are still charged,
and their priors need not be exact records to which (1) applies again.

[Lean](../../LinearMatroid/TraceEdges.lean) proves the cube edge
inequality including the union/intersection shift and the shattering
induction. The [existing code theorem](../../LinearMatroid/SlackCode.lean)
checks the shattered supports. The weighted integration, sampling,
martingale and asymptotic arguments here are written proofs.
