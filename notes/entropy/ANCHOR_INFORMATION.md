# Exact basis selection under hidden mixtures of product laws

[Hidden tiers](HIDDEN_TIERS.md) handles adversarial moves, erased samples and unknown per-label rates.

[Shared random inputs](READ_KEYS.md) replace independence by a
bounded incidence condition on the random inputs and pair domination.

**Update.** [Random suborder cuts](SUBORDER_CUT.md) recover this
bound by measuring shared information directly on the order prior.

**Update.** [Independent blocks](BLOCK_ANCHORS.md) allow arbitrary
dependence within each part of a known bounded-size partition.

Fix any matroid and any joint law of a strict input order Π and
a finite hidden variable Z. Choose reference laws Q_z on orders,
each obtained by sorting independent atomless real keys with arbitrary
label-specific distributions F_zi. All information is in bits.

**Theorem (written proof).** A deterministic comparison tree correct
on every input has expected cost

    O(n + I(Z ; Π) + E_z D(P(Π | z) || Q_z)).                   (1)

The constant is universal. The tree can depend on these laws. It sees
neither Z nor numeric keys. We assume free structural computation.

In particular for any mixture Q of h such products and any order
prior P the bound is O(n + log₂ h + D(P || Q)). Give Π law P and
draw Z from the mixture posterior given Π. By the chain rule the
joint divergence is D(P || Q), so the conditional divergence in (1)
is at most that. The bound is vacuous without absolute continuity.

* A single component includes the [uniform entropy deficit](ORDER_ENTROPY.md)
  and [independent nonidentical keys](PRODUCT_EXACT.md).
* Even exponentially many hidden products give linear comparisons
  when log h and the divergence are O(n).
* Taking Z = Π and a product on disjoint ordered supports for each
  order recovers O(n + H(Π)).

For the proof, given z and Π draw numeric keys from the conditional
reference law given that order. This lifts the target to numeric keys
without changing the conditional divergence. Posterior calculations
use this target lift. We need independence only under the reference
law, for bounding the probability of compressed messages.

## 1. Certify decisions by intervals

Use the [two endpoint orders](PRODUCT_EXACT.md#1-certifying-decisions-with-intervals)
on the active minor. A key is a point on a sorted chain or in an open
bracket between two chain labels or sentinels. Use formal positions
l_i immediately after its lower boundary and r_i immediately before
its upper boundary, inside the bracket beyond the actual interior
keys, breaking ties by ID. For a point both positions are the point.
Call the all-left and all-right placements L and R. Write Y_i(A,t)
for greedy membership with all others at A and i at t.

Contract guaranteed winners Y_i(L,r_i)=1 and delete guaranteed
losers Y_i(R,l_i)=0. These decisions follow by predecessor inclusion.
Keep the remaining minor. Each sorted point still active remains
a point. The number left undecided is exactly the sum of

    L charges    Y_i(L,l_i) − Y_i(L,r_i),
    R charges    Y_i(R,l_i) − Y_i(R,r_i).

Indeed the completion ranks cancel. Each charge is zero or one.
Points pay zero even if undecided. See the [Lean identity](../../LinearMatroid/ProductExact.lean).

Most charges will require landing in a bracket of very small reference
probability. To charge many of these simultaneously we recover the
brackets from a short message and the keys outside the charged set.

## 2. A pilot sample and a frozen batch

Use m_1 = 2^20 and m_{j+1} = 1024 m_j. Before the first stage with
m_j ≥ log₂ n, sort all remaining labels and finish. Handle n ≤ 1
directly. In a stage write m = m_j and set

    d = 2^(−m),   γ = 2^(−24),   k = d^(−4),
    s = active count,   T = ceil(γs + nd).

Stop if s = 0. Start a fresh empty chain, separate from old points.
Given the chain and public history, prepare one search per active
label i other than old points and fresh chain members.

Each elementary gap g of the chain, including exterior gaps, has score

    E[ F_zi(g) | history ],

where F_zi(g) denotes reference probability between the actual endpoint
keys, with z and both keys hidden. This differs from the posterior
probability that i lands in g. Scores sum to one. Make every gap of
score greater than d a heavy singleton. Within each light run group
gaps consecutively, closing at score at least d or the end of the run.
Each light group has score at most 2d. Use the open bracket from the
first lower to the last upper boundary. There are at most 4/d groups.
Binary search reports the group using at most m+3 comparisons. On a
null history use any valid grouping with this size cap.

Run T pilot steps. Each picks an independent uniform active ID,
skipping old points and current chain members. Ask its search and
record the report. On a heavy hit insert the key in its known slot
with independent probability d. Update the posterior. All choices
and reports are public.

Select a uniform t from 0 through T−1 independently. Use the chain
and searches just **before** pilot t+1 for a frozen batch on all
active labels, ignoring the suffix for this batch. Keep all T reports
for future posteriors. Only the prefix chain is kept as points.

* Light hits keep their reported open brackets.
* In each heavy singleton gap with at most 4k heavy hits sort those
  hits as points. If there are more, keep all their brackets instead.
  Count only labels reporting that gap as a heavy singleton.
* Merge the new sorted list with the old active points, then apply
  the interval certificates. No earlier point is demoted.

Use deterministic search paths given a report. The public record
includes the reports, promotions and merged orders needed to replay
the decisions. The stage costs O(m(s+T)) comparisons. The nd terms
cost O(n) in total as nd > 1 at every executed stage.

## 3. Few heavy hits are crowded

At any pilot prefix imagine the frozen batch. Among h > 4k heavy
hits in a gap, at least h/2 have at least k such hits on either
side in actual order. Sampling one and inserting it makes a split
with at least k original labels on both sides inside the gap.

At most n/k such splits occur. Give a gap of a labels budget
max(0,a−k). An insertion cannot increase total budget and a split
with both children of size at least k spends at least k.
See [Lean](../../LinearMatroid/AnchorInformation.lean).

Averaging over the T prefixes, the expected number of crowded hits
is at most 2sn/(Tdk) ≤ 2nd³/γ, conditionally on stage entry. This
uses no assumptions on weights.

## 4. Learning hidden anchor positions

Call a light report excessive if its bracket actually has reference
mass greater than √d for that label and component.

For each z overlay all n grids of F_zi-quantiles at spacing d/8.
Use N = 8n/d + 2 bins, padding if needed. Give each anchor its hidden
bin number in the grid for the true z. From z and those numbers,
round any reported bracket outwards. Its reference mass increases by
at most d/4. Null endpoint events have zero probability under the lift.

Before a pilot let U consist of Z and the current sorted bin numbers.
For each fixed light group the posterior probability that its
rounded mass exceeds √d is at most 3√d by Markov. For the **reported**
group this need no longer hold. Let X be the report and E the event
that it is light and its rounded mass exceeds √d. Conditional on
public history and sampled ID, the product of the marginals of X
and U gives E probability at most 3√d. Consequently

    (m/4) Pr(E) ≤ I(X ; U) + O(d^(1/4)).                       (2)

Indeed tilt that product law by 2^((m/4)·1_E) and use nonnegativity
of relative entropy to the normalised tilt. The log normaliser is
at most log₂(1 + 3d^(1/4)). The small remainder matters when summing
over stages.

The part about Z sums over **all stages** to at most I(Z ; Π) by
the chain rule. We run the whole pilot sequence even when the frozen
prefix is short. All reports and comparison results are functions
of the order and independent random tape.

Within one stage condition on Z for the remaining part. Initially
the bin list is empty. Each report spends its conditional mutual
information with the list out of the list's conditional entropy.
Only insertion replenishes it. Given the report and insertion coin
the slot is known. It suffices to sum the conditional entropies of
the inserted bin given the old bins, Z and the public history
through that insertion decision.

With sentinel bin numbers 0 and N+1, an insertion divides a numeric
span a+b into spans a and b, allowing zeros. Send the smaller span
and its side in O(1 + log₂(1+min(a,b))) bits by a prefix code.
The potential Σ log₂(1+span) increases by at least

    log₂(1+min(a,b)) − 1

since (1+min(a,b))(1+a+b) ≤ 2(1+a)(1+b). Thus for u insertions
the total length is O(u + u log₂(1+(N+1)/u)) by concavity, using
u+1 ≤ 2u for positive u and zero cost at u=0. Expected insertions
are at most dT. Jensen and T ≥ nd bound the conditional entropy
bill by O(mdT). Inserting only rarely is useful here.

Write I_j for the expected Z information from the pilots at stage j,
zero on runs that stopped earlier. Sum (2) and multiply by s/T ≤ 1/γ
to convert a sampled ID to the frozen batch at a uniform prefix.
This factor is fixed at stage entry, so terms proportional to T
become proportional to s. The expected number of excessive light
hits is at most

    O(I_j/(γm) + nd + nd^(1/4)/m).

Let B be the sum over stages of m times charges on crowded or
excessive hits, counting both orientations. Thus

    E B = O(n + I(Z ; Π)).                                     (3)

All remaining charges are on light hits of actual reference mass
at most 2^(−m/2). Denote their total weighted count by W.

## 5. Many small brackets cost divergence

For each label with any charge counted in W select its last such
stage, breaking ties between orientations arbitrarily. Its chosen
m pays at least a quarter of all its weights, by geometric growth
and at most two charges per stage. Keep just the orientation with
greater total chosen weight. Call these labels saved and their
chosen weight sum V. Then V ≥ W/8.

Fix z and the independent random tape. Here is a prefix message.

1. Send the common orientation, and for each original label zero
   if unsaved or its chosen stage index in unary if saved. Use a
   terminating zero in either case.
2. Send the stage sizes s in advance, padding stopped stages with
   zero. This costs O(n) bits in total. At each executed stage send
   all T pilot reports in m+3 bits each, including a skip symbol.
   Also send the s-bit greedy basis of the selected orientation's
   completion in public active-ID order.
3. For each label saved at a **later** stage send its current frozen
   group in m+3 bits. Such a label is active and cannot already be a
   permanent point. If it is a point in the current frozen batch
   it cannot later be charged, so this report always exists.

Given z and the tape, the probability under the independent reference
product of **any specific message** is at most 2^(−V/2).

To see this, first expose the reference keys of every unsaved label.
Proceed chronologically, revealing the keys saved at each stage
only after identifying their required brackets. The pilot reports
determine the entire chain by ID, since every insertion is in a
known slot. The public posterior can be replayed from reports, even
when a pilot in the ignored suffix used a still hidden label. Every
anchor in the frozen prefix is already exposed, as a permanent point
cannot be saved now or later.

Other than labels saved now, all frozen placements are known. Indeed
later labels' groups were sent, and earlier and unsaved keys are
available. The unknown reports are light, so they cannot influence
the heavy hit counts. Sorted promotions and merged point orders
can therefore be reconstructed as well.

Suppose the direction is L. Every label saved now wins at L but
loses when moved alone to its right endpoint. At the recorded basis
its threshold is the **earliest exchangeable outsider**. All outsiders
have known positions. In direction R every saved label loses at R
but wins when moved alone to its left endpoint. Its threshold is the
**latest exchangeable basis member**, again known. These are the
usual [greedy thresholds](ORDER_ENTROPY.md#the-algorithm-and-the-quantity-we-will-encode).
For example a loser's fundamental circuit must have all its other
members before it to span it, and the winner statement follows
by duality. No threshold name needs sending.

For each saved label this forces at most one of its frozen search
groups, by the disjoint formal endpoint ranges. That bracket must
have reference mass at most 2^(−m/2), which can be checked from z
and the exposed boundary keys. Reject inconsistent messages. Under
the product, the hidden keys of this stage independently hit their
required brackets with joint probability at most 2^(−m/2) per key
multiplied together. Reveal them, replay the public state and continue.

This is a bound by iterated integration. We impose only the required
bracket tests on newly exposed keys, ignoring any additional restrictions
from the message. We never assume independence conditional on having
generated that message.

## 6. Closing the accounting

Write A = Σ_j m_j s_j over executed stages. The surviving counts give

    A ≤ m_1 n + 1024(W+B).

The final sorting bill is covered by the same right hand side up to
a constant factor, since the next m dominates log₂ n. The message
length satisfies

    length ≤ O(n) + V/128 + (2γ + 1/m_1) A.

Indeed earlier groups for a saved label cost at most 2m/1023 bits
and its unary stage index adds at most m/1024 for chosen scale m.
Pilot reports cost at most 2γA + O(n) since T ≤ γs + 2nd.
The completion bases cost at most A/m_1. The explicit sizes allow
parsing without any numerical key.

Let D be the mean conditional divergence in (1). By data processing
to the message conditional on Z and the tape, the reference probability
bound and prefix coding give

    D ≥ E[V/2 − length]
      ≥ E[(1/2 − 1/128)W/8 − (2γ + 1/m_1)1024(W+B)] − O(n).

The coefficient on W exceeds 1/20. Thus E W = O(n + D + E B).
Combine with (3) and the comparison bill to prove (1). Fix a tape
with at most the average cost under the target. Every tape gives
correct answers on every order.

## Consequences and limits

For a **fixed** reference mixture Q with h components one randomised
exact tree works for all target priors at once, with the bound
O(n + log h + D(P || Q)). Indeed the payoff expected cost minus a
fixed constant times D is concave in P and linear in the distribution
over exact trees. Apply finite-dimensional minimax on the support
of Q, caching repeated comparisons to leave finitely many trees.
Equivalently for its seed-mean comparison cost c(π),

    log₂ E_Q 2^(c(Π)/C) ≤ n + log₂ h

for a sufficiently large universal C, by tilting Q. This is a tail
bound under Q for the mean cost on an order. It gives no linear
bound on every individual order.

[Lean](../../LinearMatroid/AnchorInformation.lean) checks the deep split
count, the span inequality for coding insertions, cost absorption and geometric
charging. The [endpoint identity](../../LinearMatroid/ProductExact.lean)
is also formalised. The information argument, decoder and full
algorithm remain written proofs. Neither the huge constants nor
the posterior computations are intended for implementation.

## Adversarially moving labels

Let Π' be coupled to Π so that deleting h labels gives a common
subsequence, where the deletion set and h may depend arbitrarily on
both orders. Then (1) holds for solving Π' with the **original**
information and divergence terms and an additional O(E h · log₂(n+1))
comparisons. In particular O(n/log n) arbitrary moves are affordable
after drawing independent, nonidentically distributed keys.

Here are the modifications. Choose metadata J specifying the moved
labels, their order in Π', the runs they form there, and for each run
the IDs of its two neighbouring unmoved labels or exterior sentinels.
Send a bit mask and lists of IDs with delimiters, giving

    H(J) ≤ O(n + E h · log₂(n+1)).

Draw original numeric keys by the lift above, independently of the
edit given Z and Π. Replace the moved keys by strictly ordered values
inside the indicated gaps using only J and the neighbouring unmoved
keys. One can first map the original line strictly increasingly into
(0,1) and use sentinels 0 and 1. The resulting order is Π'. Use its
keys as the hidden anchor positions but retain the **original** F_zi
in that coordinate system for scoring. Rounding outwards still works
even on bin boundaries by continuity of those laws.

In the pilot proof use latent variable (Z,J). Total pilot information
about it is at most

    I(Z,J ; Π') ≤ I(Z ; Π) + H(J),

since Π' is a function of Π and J. Count all charges on moved labels
and their at most 2h neighbours as exceptional. Their total weight
is O(h log₂(n+1)) by geometric growth. All other charges are treated
as before. For the message argument condition on Z,J and the tape,
using the **original** independent product given Z as reference.
The extra conditional divergence of original keys is at most H(J)
by the chain rule. No protected label is saved, so the initial
exposure of unsaved keys suffices to construct all replacement
values. On inconsistent reference draws reject impossible metadata.
The iterated integration for saved keys is unchanged. This proves
the edit claim without identifying any moved label at execution time.
