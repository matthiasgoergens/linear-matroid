# Transfer the full prediction budget across a grid

[Direct gap search](DIRECT_GAPS.md) used exact local solutions and
reported one polarity. We can keep every membership bit and use
arbitrary predictors. In particular a slice that is only slightly
easier than the record now earns credit in proportion to the difference.
The result includes all the large components at once.

[Adaptive selection](CONDITIONAL_INTERVALS.md) gives a related guarantee on the actual conditional law for intervals chosen using a public transcript.

## The common price

Use the price 1/R and ceiling from the [local record](../prediction/LOCAL_RECORD.md).
Put d = 0.1735 and η = 0.001. For a prior π on a matroid M write

    V(M,π) = min E [wrong membership bits + comparisons/R],
    W(M,π) = sum of variances of the membership bits,
    D(M,π) = d |M| + η W(M,π) − V(M,π),
    D(M)   = min over π of D(M,π).

The minimum defining V permits any output mask. D is nonnegative
through the size ceiling and the record has D(M,π) = 0. Also
D(M) ≤ d |M| by the point mass on one order. All these quantities
can be used by a nonuniform comparison tree. In particular D(M)
only uses the unweighted matroid and fixed constants. Finite
supports, comparison trees with repeated queries pruned and
compactness suffice.

An ordered refinement **can only increase total D**. More precisely
for an ordered partition of N with slice components Nᵢ,

    D(N) ≤ Σ D(Nᵢ).                                            (1)

Draw independent minimising laws on the components, concatenate
in slice order and choose a fixed order of summands within each
slice. The component answers are the global bits, so the variances
add. A global predictor restricted to a summand can simulate every
other order by private randomness. It pays just its internal
comparisons on that summand since cross comparisons are fixed.
Thus the sum of local V is at most the global V on this product law.
Subtract and minimise. The same proof works for further ordered
refinements chosen separately in each summand.

## The inequality

On any M,π through the ceiling, with n labels, prepare a grid of
at most k buckets as in DIRECT_GAPS, at expected cost P. Let
a = max(1, ceil(log₂ k)). Suppose 0 < δ ≤ d and

    D(N) ≥ δ |N|    for every nonempty N of size at most a.    (2)

It suffices to check minors of M. For instance, it is enough to
have a predictor on each such minor of expected Hamming error plus
priced comparisons at most (d−δ)|N| on every order. For a fixed
smallest record, some positive δ always exists at a < n by
minimality and finiteness. The magnitude matters.

Let s count labels in components of the actual grid slices of
size at most a. Sum D on the remaining components to get B. Then

    E [B + δ s/2] ≤ D(M,π) + P/R + O(n/(δR)).                  (3)

One may add η times the expected squared movement of the membership
marginals during preparation and search to the left. The search
identifies the exact buckets of all but at most 2 E s expected
labels. The address phase alone costs O(n) expected comparisons
after preparation.

On the record with linear preparation and constant δ this gives

    E Σ D(Nᵢ) = O(n/R)

over **all** components, since the small ones contribute at most
ds. For any ε > 0, components with prediction deficit at least ε
per label cover O(n/(εR)) expected labels. This includes components
with an exact solver at rate (d−ε)R, but does not require exact
solutions. The comparison rate in the smaller problems is measured
at the very same price as in the parent.

## Prove both polarities together

Use the closing message and address search of DIRECT_GAPS §§1–2,
blanking exactly the small components. Every large component closes
on arrival and becomes one fresh piece. All other pieces are of
size at most a and use exactly the s remaining labels together.
Consequently the sum of D over the hidden pieces is at least B + δs.

For m omitted addresses, E m ≤ 2 E s. On these m targets use the
row lemma at depth ceil(16(m+bits)/(δm)) for a message of length
bits = O(n). Skip this for m = 0. This costs O(n/δ) comparisons.
All interpiece exchanges of the true witness are certified forward
outside a vertex cover of size at most δm/16.

Search publicly for **any** basis A, partition into pieces U, and
set Z of at most δm/16 labels covering every uncertified interpiece
exchange at A. For each U take the projection

    N_U = (M / (A − U)) restricted to U.

Maximise Σ D(N_U). There is no prescribed component size, no
ordering constraint on the pieces and no requirement that A
could be optimal. The hidden partition at the true optimum is
feasible, so the public sum is at least B + δs.

### Why arbitrary public pieces work

Compare two masks, the global optimum and the union of the exact
projected optima. Force A's decisions on Z in both problems.
Contract Z ∩ A and delete Z − A. The remaining basis is A − Z.
Exchanges at it are exactly the original exchanges on surviving
endpoints, by lifting each swap. Projection to a surviving piece
commutes with this forcing by the definitions.

In the forced problem every local winner wins globally. At the
rank test in its piece the other basis rows are contracted. Every
cheaper exterior outsider has fundamental circuit supported on
these contracted rows and cheaper basis rows of the piece, since
each crossing row precedes it by a certificate. Thus restoring
all cheaper exterior labels preserves the rank gain. Undoing the
contractions only helps by diminishing returns. The local ranks
sum to the global rank, so the forced masks agree on **every**
survivor. No assertion about independence of unions of arbitrary
projected bases is needed.

By [batch forcing](../prediction/BATCH_SPILL.md), undoing the
fixings on either side changes at most |Z| other bits. On Z itself
the original masks differ by at most |Z|. The total discrepancy
is at most 3|Z|. This uses the direct sum of projections on the
local side.

### Use the actual conditional laws

After the public search run optimal predictors for V on the
projections with their induced posterior laws, ignoring sibling
information. Their exact targets differ from the parent mask by
at most 3|Z| bits. By the triangle inequality this adds at most
3|Z| to the Hamming loss, even for infeasible predictions.
The sum of the conditional bit variances changes by at most the
conditional expected discrepancy since p(1−p) is 1-Lipschitz.

Write J for the expected total squared marginal movement from
the initial prior to the search leaf. The [compression calculation](../prediction/LOCAL_RECORD.md#charge-a-compression)
with no removed coordinates gives

    E Σ D(N_U) + ηJ
       ≤ D(M,π) + (P + O(n/δ))/R + 3(1+η) E |Z|.

Indeed it even bounds the sum of the posterior deficits, which
dominate the structural minima used in the search. Now
16 E |Z| ≤ δ E m ≤ 2δ E s. Absorb the last charge into δ E s
to get (3). This is where using the same two-sided mask avoids
a constant-factor loss in the child values.

## Hindsight cuts and limits

On the record take t uniform draws with replacement with
t log₂(2t) = O(n), and require (2) through size ceil(log₂(2t+1)).
For fixed δ the maximum summed deficit of slice components over
all partitions into at most k consecutive intervals satisfies

    E max Σ D(Nᵢ) ≤ O_δ(n/R + kn/(t+1)).

Fix a maximising partition given the order before sampling.
Refine by the sampled singleton and gap grid. By (1) the total
cannot fall. On buckets meeting a helper divider the refined
components cost at most d per label in deficit. Their expected
volume is at most 2kn/(t+1) by [the missed runs argument](DIRECT_GAPS.md#4-dividers-chosen-after-seeing-everything).
Elsewhere the refined components are the grid components.
This proves the claim.

## One label, all interval lengths

Take k ≥ 3 and t ≥ kR in the preceding result. Set
b = ceil(n / floor((k−1)/2)). For an interval I of positions let
M[I] contract everything earlier and restrict to I. On each order
put

    F(x) = max { D(M[I]) / |I| : x lies in I, |I| ≥ b }.

For a uniformly chosen label x on the record,

    Pr[F(x) ≥ ε] ≤ O_δ(1/(R ε))          for every ε > 0.       (4)

In particular for all but O_δ(n/√R) expected labels, **every**
interval containing the label at all lengths from b to n has
deficit at most 1/√R per label. There is no logarithmic charge
for the number of scales or positions. The same estimate holds
if D(M[I]) is replaced by the sum over its direct summands.

Fix the order. From the intervals witnessing the event choose a
longest, remove everything intersecting it, and repeat. Each
removed interval lies in the selected one enlarged by its length
at each end. The number of bad labels is therefore at most three
times the selected volume. The chosen disjoint intervals fit in
a partition with at most k cells, by filling the intervening gaps
and the two ends. Their summed component deficits are at least ε
times their volume by (1). Apply the preceding expected maximum
bound and divide by nε.

For each such interval with deficit at most ε|I| there exists an
order law on its minor under which every predictor pays at least
(d−ε)|I| in errors plus comparisons divided by R. Indeed use a
minimiser defining D. In particular its worst-input exact rate
is at least (d−ε)R. The hard law can differ across intervals.
We have not proved that the conditional input inside an arbitrarily
chosen hindsight interval follows such a law.

The hardness survives arbitrary small minor edits. Fix any such
interval and its minimising law. For any minor N obtained by
contracting and deleting u labels, pass to the induced order on
the rest. Simulate its optimal predictor and guess the forced
statuses on the removed labels. The parent loss increases by at
most 2u, including spill. Thus even on this induced law

    V(N) ≥ (d−ε)|I| − 2u.

One parent law works for every fixed choice of edits. No union
bound or reselection of the law is needed. This statement does
not grant an adversary the ability to choose the edits after seeing
the new order drawn from that law.

The obstacle in taking k close to n is (2) through logarithmic
size. If δ tends to zero the search bound for the small population
deteriorates to O(n/(δ²R)) on the record with O(n) preparation.
Minimality alone gives no useful uniform lower bound on δ. The
general problem remains open.

[Lean](../../LinearMatroid/GridDeficit.lean) checks the all-bits
rank implication given the local span and rank-sum hypotheses,
the discrepancy accounting, the refinement arithmetic and
absorption in (3), and the interval bounds used in (4). The projection construction, probability and
optimisation arguments are written proofs.
