# How much order do the exchange witnesses need?

A sample of the true order can disclose far too much. We can instead
sample from **any order respecting disjoint intervals of allowed gaps**.
The pivots themselves need not stay in order. Even the constraints
from different visits can be treated separately.

## Why abandon the true suborder?

Use the [random lists](ARROW_CUT.md#a-limitation-even-with-order-dependent-cuts)
of N = ⌈2^(n√log₂ n)⌉ orders, with no two agreeing on any t labels,
t = ⌈4n/√log₂ n⌉. Take the uniform prior on the list. Any view
meeting each d-set with conditional probability ≥ a for each order
has conditional probability ≥ a−dt/n of having size at least t.
Average over a random d-set, which hits any smaller sample with
probability at most dt/n.

If the view includes the true suborder, on that event it determines
the whole input. In fact for **any** deterministic transcript T,

    I(T ; view) ≥ (a−dt/n) H(T).

Thin the event privately to probability exactly a−dt/n given each
order (for large n). The view knows the order on success so this
is a channel from the view. Its output is T or an independent erasure.
Thus [the single-view test](THIN_VIEW.md) for all transcripts fails
with any constant b < a and linear additive error, by taking T to
be the sorting transcript.

## A replacement test

Run the [sparse-view solver](VIEW_REPLAY.md#one-visit) with d = 8,
A = 4^d, η = 1/(168A), and a sufficiently large constant m. Use its
volume cap or the alternative cap below. The true prior drives all
posterior choices. The following construction happens after the run.

For each rich loser mark the eight latest exchangeable winners,
and for each rich winner mark the eight earliest exchangeable losers,
in local increasing cost order. All eight lie strictly inside the
reported bracket by optimality and richness.

**The decoder can learn the marks in O(s) bits per visit of size s.**
Send the local optimum and rich mask. Separately for each direction
send each label's number of marks received, in unary. The counts
determine the entire incidence table. Indeed any alternative table
with the same column sums, eight distinct legal choices per rich row
and no other marks has the same total sum of selected ranks. Each row
of the original table uniquely maximises this sum in the loser case
and minimises it in the winner case. Exhaustive reconstruction needs
no weights.

For every mark impose a demand on the marked label. Its allowed
positions are the final chain gaps projecting to the row's reported
bin at the time of that report. These are consecutive, since later
insertions subdivide gaps. Intersect all demands on each label y
in this visit to obtain [l_y,u_y], using all gaps if unmarked.
The actual position works, using the gap immediately before a pivot
for that pivot's own position. Strict containment excludes equality
with an endpoint of a demanding row.

Impose just these precedences on a substitute order of the labels

    y before z whenever u_y < l_z.

They are necessary and sufficient for assigning allowed gaps
nondecreasingly in that order. Scan from gap zero, taking the maximum
of the previous gap and the new lower endpoint. Failure would exhibit
a reversed precedence. Reflect local orders for reversed dual calls.

Choose either of two experiments, with a reference law fixed given
the independent tape R, before seeing the input.

* Use one substitute order for the whole run. Require the union of
  the precedences over visits, translated to original orientation.
* Use fresh orders per visit. Index independent keys by visit number
  and original label, ignoring unused coordinates.

Take independent continuous keys, uniform by default. The key laws
can differ by coordinate. In the fresh version they may even be
chosen from the public history at visit entry. Use independent
uniform seeds as the reference coordinates and fix a rule turning
each seed into its key given that history. Evaluate this rule along
the true run when defining the constraints. During replay the
decoder already knows that history before needing the keys. Let q be the reference probability of
satisfying **all** the required precedences and D = E log₂(1/q).
With uniform keys in the first experiment q is the number of linear
extensions divided by n!. In the second it is a product of local
fractions. The actual order certifies feasibility in both cases.

**Theorem.** Write V for expected visited volume. If

    D ≤ 2mV + B,                                                    (1)

then an everywhere correct deterministic tree takes O(n+B) expected
weight comparisons under this prior. The algorithm does not see the
substitute orders. In particular it suffices to establish (1) with
B = O(n) for each prior and matroid with uniform constants to obtain
the desired worst-input expected linear bound by finite minimax.

## Proof

Given the whole run draw the reference keys conditioned on satisfying
the precedences. Reveal to a hidden decoder an independent 1/8 sample
of coordinates with their raw seeds and the mask, denoted Y. For the
pre-fallback comparison transcript T,

    8 I(T ; Y | R) ≤ D.

Indeed the conditional seed law given the run has divergence log₂(1/q)
from the product. Mixing over runs given T,R can only reduce mean
divergence. Apply the [coordinate argument](THIN_VIEW.md#a-projection-onto-keys-with-bounded-sharing)
to this conditional divergence. Each coordinate survives with
probability 1/8, and the mean marginal divergence bounds the mutual
information. This avoids charging H(T|R) a second time. One may use
uniform random permutations via independent continuous keys since
the conditioned densities are bounded for each finite instance.

At each visit send the incidence code, the pivot insertion tree
shape and a merge word encoding the nondecreasing assigned gaps
of the sampled labels in substitute order. All cost O(s) bits.
The [shape decoder](COARSE_REPLAY.md#a-code-for-all-cuts-of-a-growing-chain)
identifies current gaps by their final ranges without seeing future
pivots. If a row has any sampled mark, take the first by ID.
Its assigned gap projects to the correct report. No comparison of
its true key with a pivot is needed. Otherwise use the ordinary
m+5 bit reply. Send ordinary comparisons literally.

Each rich row has hit probability 1−(7/8)^8 > 1/2, even when the
same coins serve multiple visits. Write Q,L for expected pivot and
low-count totals. The [progress and surprise bounds](VIEW_REPLAY.md)
and this code give, for K independent of m,

    Q+L ≤ 5A n + 7A ηV,
    m(V−Q) ≤ H(T|R) ≤ m(V−(V−Q−L)/2) + KV + D/8.

Using (1) gives 2mV ≤ 12m(Q+L) + 8KV + B. Take m ≥ max(8,16K).
This yields mV ≤ 60mA n + B. Fallback costs O(V) in expectation
and one can fix a tape of at most mean cost.

## The same random lists pass the replacement test

Use one uniform substitute order. With high probability over the
list, **simultaneously for every partial order P** on the labels,

    empirical mass of extensions of P ≤ 2 q(P) + 1/√N,

where q(P) is uniform extension probability. For the binomial count
X, E 2^X ≤ exp(Nq(P)), so the failure probability per P is at most
2^(−√N). Union bound over at most 2^(n²) relations. This coexists
with the no-agreement property. Fix such a list. The following works
even for a matroid chosen after seeing it.

Cap the sum of visited sizes and ordinary (non-gap) comparisons at
C = ⌈n(1+log₂(2n))^(1/4)⌉. On reaching C, finish any just-started
gap experiment, then abandon and use an independent [FLOOD](../general/FLOOD.md)
solve on the original input. The counter is at most C+n. Its mean
is O(V), so the expected fallback bill is O(V). The progress proof
still counts the hypothetical full children of interrupted visits,
using fresh remaining coins and true sample answers. Discarding
unstarted children only decreases charged volume. Every started
visit still contributes all its gap reports.

Fix the tape. Record T and all the incidence codes. This is at most
O_m(C+n) bits even literally, with expected length ≤ (m+K')V
averaged over tapes, K' independent of m. The code is decodable by
simulation. The record determines the precedences and has conditional
probability p ≤ 2q + 1/√N since every realising order extends them.
For p ≥ 2/√N we have log₂(1/q) ≤ log₂(1/p)+2. Other records together
have mass at most 2^O_m(C+n) · 2/√N, and log₂(1/q) ≤ log₂(n!) there.
Thus D ≤ (m+K')V + 2 + o(1), as required after increasing m.

This separates two sufficient tests. It does not settle (1) for
arbitrary priors. One concrete remaining question is whether choosing
the reference key distributions to fit the prior can always make
the disjoint-interval constraints sufficiently probable.

[Lean](../../LinearMatroid/ProxyGaps.lean) checks the exact interval
criterion and the rational volume calculation. The probabilistic
and algorithmic arguments above remain written proofs.
