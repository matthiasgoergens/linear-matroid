# Research status, 29 December 2026

[One nearby order](notes/packets/BLOCK_GUARD.md) replaces the sum over thinning scales by exposure in a single extension advancing at most ηn labels for arbitrarily small fixed η. The missing step is constructing suitable blocks.

[Restoring one sampled key](notes/packets/BLOCK_RESTORE.md) gives a computable upper bound in expectation for prediction errors on arbitrary matroids. All single-key removal tests together cost linear expected additional comparisons. The overlapping block criterion uses no prior.

[Fitting local cutoffs](notes/rivals/BLOCK_FIT.md) decodes overlapping blocks using no labelled examples. For a fixed number of interval layouts this gives exact expected linear comparisons under a quantitative near-independence condition, averaging over a known prior and algorithm coins.

[Near independence and interval quotas](notes/rivals/TIGHT_QUOTA.md) rule out a linear number of uncertain rejections explained by intervals in any cheaply chosen layout on hard priors with sublinear total correlation. For several interval layouts, sorting small blocks leaves arbitrarily little answer entropy per label under near independence.

[Resampling one synthetic price](notes/rivals/PRICE_SWITCH.md) after linear expected comparison cost gives three possibilities. The answer bits are nearly independent, the expected switch is large, or linearly many disjoint pairs frequently change together without being symmetric exchange partners.

[Certain calibrated partners](notes/rivals/CALIBRATED_BRIDGE.md) can hide arbitrary matroid optimisation on one designated label per pair. Every marginal is half, yet all comparisons outside the designated labels together reveal nothing about their answer.

[Partial groups](notes/rivals/PARTIAL_LEAKAGE.md) let us predict on just the small groups with few external threshold partners. The error exponent 1/d for group size d is sharp when the remaining labels are unrestricted.

[Probe padding](notes/adaptive-tests/PILOT_PADDING.md) embeds arbitrary two-basis problems with growing freedom in both orientations, yet every bounded-block forced majority test with q ≥ 3 predicts only a vanishing fraction of labels in expectation.

[Mixed blocks](notes/adaptive-tests/MIXED_FREEDOM.md) can defeat the binary forest count. On binary matroids, if many labels can reach high thresholds using bounded blocks, disjoint local minima already give many accurate predictions.

[Matroid freedom](notes/adaptive-tests/PILOT_FREEDOM.md) bounds how many sampled copies can win. On two binary bases with blocks of size at most s contained in individual bases, only O(sn/q) labels can reach the majority threshold.

[When scaling leaves ranks unchanged](notes/adaptive-tests/PILOT_RIGIDITY.md), every majority test with q ≥ 3 rejects every label. Some binary matroids force this for all exact block presentations even with linear-size blocks, in both orientations.

[Forced demand](notes/adaptive-tests/FORCED_DEMAND.md) bounds sample error using only the demand trapped in each resource set. A block contributes in expectation only when its own sampling coin changes its demand at the maximiser.

[Redistributing sampled demand](notes/adaptive-tests/FACE_REPAIR.md) extends the capacity bound to bounded private blocks. For example, the repeated union can include a private matroid on every block.

[Counting capacity increases](notes/adaptive-tests/PILOT_BREADTH.md) gives expected linear comparisons for the union of k copies of any matroid when k ≥ L^(1+η) for any fixed η > 0, with L = ⌈(1+log* n) log₂(2+2 log* n)⌉.

[One comparison per external threshold](notes/adaptive-tests/PILOT_THRESHOLD.md) gives exact expected O(n + h L 2^O(√log₂(2L))) comparisons for bounded blocks coupled through h hidden bits. This includes matching with arbitrary eligibility and h slot types on every weight order, with L = ⌈(1+log* n) log₂(2+2 log* n)⌉.

[Hidden coordinates](notes/ideals/COORDINATE_OWNERS.md) force Θ(log log n) comparisons to choose sparse competitor lists on a family of two-basis transversal inputs with few tight witnesses. The bound concerns this preparation, and the family itself admits linear comparisons.

[Runs of quota membership](notes/ideals/RUN_PRICES.md) extend the local price bound to arbitrarily large overlapping sets when the row order has n 2^O(L) total runs across labels. Four public lists per run suffice to localise the hidden owners.

[Local prices](notes/ideals/LOCAL_PRICES.md) let a hidden collection of overlapping sets protect incoming exchanges. For matroids presented by f upper quotas of size at most 2^O(L), exact optimisation takes expected O(n + f L^(1+η)) comparisons for every fixed η > 0, with L = ⌈H log₂(2H)⌉ and H = 1 + log* n.

[Guarded chunks](notes/ideals/GUARD_CHUNKS.md) allow approximate grouping in the true exchange graph. Reusing retired chunks avoids exponential error growth and gives exact expected linear comparisons at O(n/(H log⁴(2H))) blocks and O(n/(H log³(2H))) exceptions for H = 1 + log* n.

[Sampling interchangeable copies](notes/projections/CLONE_SAMPLE.md) reduces general linearity to predicting two-copy counts at any fixed positive sample density, even 1%, with absolute error one third of sample size and any fixed positive success probability.

[Approximate sample counts](notes/projections/SAMPLE_SCORE.md) suffice for general linearity if, for example, on a random three-quarter sample of a two-basis input we can guess the released counts within 0.07n total absolute error with any fixed positive probability in expected linear comparisons.

[Expected residual rank](notes/projections/RESIDUAL_PROFILE.md) determines the worst possible concentration of projected winners and strengthens the fractional contraction test.

[Fractional contractions](notes/projections/GREEDY_CONTRACTION.md) give a rank-saving test for any prescribed feasible inclusion probabilities. Random priorities on an auxiliary matroid also let the contraction packets obey a basis constraint.

[Distinct winners](notes/general/FLAT_SUPPORT.md) charge deterministic flat searches to the number of distinct keys returned across a batch. Two low-rank trims also give linear comparisons when every basis differs from a reference basis by O(n/log log n) exchanges.

[Lists of approximate answers](notes/prediction/MENU_ROWS.md) allow s = ⌊n/log₂(2n)⌋ mistakes and 2^s guesses. On any known prior, even a constant probability of covering the answer with such a list in O(n) expected comparisons would imply exact linearity.

[Saving one comparison](notes/prediction/LAST_BIT.md) reduces expected linearity to beating 50% success by a constant on uniform tables of 2^(Ln) orders in Ln−1 comparisons, for one fixed L. Even n/log²(2n) membership mistakes are allowed.

[Splitting at flats](notes/general/FLAT_SPLIT.md) gives deterministic O(n + r log₂(2+log₂(r+1))) comparisons at rank or corank r. The same bound holds for r set minima on n keys when r ≤ n.

[Small projections](notes/prediction/ROW_PROJECTIONS.md) sharpen the conditional table lower bound. Every sufficiently large suborder would identify the row, and an exact linear-cost basis solver on the table would reveal all but o(n) bits of its identity.

[Predicting before identifying the row](notes/prediction/TABLE_CUTOFF.md) gives a sharper dichotomy. If linearity fails, on some uniform tables every strategy abstaining below n¹² remaining rows earns at most a vanishing reward per comparison.

[Universal samples](notes/sampling/FILTER_PORTFOLIO.md) reduce the randomness for recursive sample selection to O(1 + log log log n) bits. Filtering still uses additional coins.

[Separated tables](notes/prediction/SEPARATED_ORDERS.md) reduce the general question to predicting five sixths of the answer on one uniform hidden row of a public table of n² 2^(Ln) distinct orders.

[Connected witnesses](notes/sampling/MIXED_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when no direct-sum minor has t small connected components
each containing both a long circuit and a long cocircuit.

[Paths with a common cut](notes/sampling/PATH_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when a direct sum of t circuits of size k+1 is excluded
as a minor, for every fixed k. The dual exclusion alone also suffices.

[Four-element circuits](notes/sampling/FOUR_FILTER.md) give a one-sided exclusion theorem.
Excluding a direct sum of t such circuits suffices for deterministic
O(n log₂(2t)) comparisons. The dual exclusion alone also suffices.

[Parking early keys](notes/batches/PARKED_EXTREMA.md) gives deterministic linear filtering
for a supplied basis under the circuit exclusion alone at fixed k,t.
The choice of sample is a separate step.

[Shuffling a public list](notes/prediction/SHUFFLED_LIST.md) reduces expected linearity to
predicting five sixths of the bits with subexponentially small or better
success probability on many copies with known order counts.

[Forecasting the remaining gaps](notes/general/GAP_FORECAST.md) gives exact
deterministic O(n log₂(2+log₂(n+1)) + h) comparisons for submodular
greedy with answer code length h. A single matroid needs just n answer bits.

[Charging average visits](notes/general/PACKED_FUTURE.md) gives exact expected
O(n H log₂(2H)) comparisons for H = 1 + packing depth. The predictor
can use the maximum average number of active visits over legal trees.

**[Counting future splits](notes/general/FUTURE_TREES.md)** gives deterministic
prediction and exact expected O(n H log₂(2H)) comparisons on every
matroid, H = 1 + log* n. A single pass prices each split by how
many continuation trees it leaves. Lean verifies the core accounting.
The complete algorithm has a written proof.

[Deterministic multiselection](notes/pivots/PREFIX_MENU.md) turns short prefix
lists into exact smaller problems. With 2^d options per cut the
worst comparison rate is within constant factors of 1 + the
general rate on at most d labels.

[Separate prefix codes](notes/pivots/SLICE_MASKS.md) constrain hypothetical hard
priors. Even the worst local prefix in each block of an approximate
split must have sublinear total expected description length.

[Overlapping local bounds](notes/cuts/PATCH_COVER.md) give exact optimisation
with a fractional cover at each rate. In a fundamental graph layout
each vertex pays the general solver rate at its neighbourhood span.

[Recovering trigger order](notes/general/PORTAL_FLOOD.md) improves the bound at
packing depth h to O(n H log₂²(2H)) for H = 1+h. Prediction is
deterministic. Exact optimisation uses randomised repair.

[Fractional replay](notes/entropy/FRACTIONAL_REPLAY.md) simulates adaptive anchor
queries by predicting half the information on each transcript.

[Choosing groups for local prices](notes/certificates/SHIFT_LOAD.md) can require
linear preliminary comparisons on connected simple cosimple binary
matroids with two disjoint bases. Fixed pairs nevertheless give
a rank approximation leading to linear comparisons on all orders.

[Local loads](notes/certificates/LOCAL_LOAD.md) allow prices relative to overlapping
public groups and remove the minimum code length. A deterministic
ticket argument replaces minimax and rounding. [Scrambled
blocks](notes/certificates/SCRAMBLED_LOAD.md) separate global from local ranks on a
connected truncation of a partition matroid.

[Loads on hidden rectangles](notes/prices/ROUTE_LOAD.md) show that any hard
sequence must permit sparse selections with arbitrarily large fixed
degree at almost every label, yet arbitrarily small logarithmic load
at each internal node of a hidden network. Failure gives an exact
linear-comparison criterion via nominations.

[Arrival scores](notes/projections/ARRIVAL_SCORES.md) give exact splits from a spanning
forest of any reference basis. One marked label suffices to encode
general optimisation if the least safe scores are required.

[Local scores](notes/ideals/PARALLEL_SCORES.md) give many simultaneous tight cuts.
A parallel-pair inequality suffices and a matching charges mistakes
once across all score levels.

[Guess a comparison and split](notes/ideals/PARALLEL_SPLIT.md) gives two ordinary
minors even when the guess is wrong. A local parallel-pair test
characterises all auxiliary matroids giving such splits.

[Direct-sum minor stability](notes/ideals/SUMMAND_DISTANCE.md) shows that rank
error of range d costs at most 2d whole summands, sharply.
[Essential ideals](notes/ideals/ESSENTIAL_IDEALS.md) give the largest set of
quota implications preserving all possible greedy answers.

[Dyadic rectangle completion](notes/layouts/TILE_PIVOT.md) gives linear expected
comparisons for representable matroids when one prescribed release
per level has linear area. The final optimum alone need not control
those releases.

[Unions with large, overlapping operands](notes/adaptive-tests/UNION_ROUTES.md) admit
expected linear comparisons for arbitrary mixtures of paving, dual
paving and bounded-size matroids with linear total incidence. The
same holds for rank errors O(s/log₂²(2+s)) from uniform on s labels.

[Linear comparisons through sparse submodular tables](notes/adaptive-tests/ROUTE_TIMES.md)
gives exact expected linear comparisons for O(n) bounded-arity,
bounded-width tables with unrestricted variable degrees. This includes
unions of arbitrary bounded-size matroids with O(n) total incidences.

[Three unavoidable families](notes/prices/LAMINAR_OBSTRUCTIONS.md) characterise
bounded binary packing height. Excluding one fan, one laminar matroid
and the dual of one laminar matroid suffices for exact expected linear
comparisons. The class may contain every nested staircase.

[Linear comparisons from excluding a fan and a staircase](notes/prices/BINARY_PACKING.md).
A tree of connected direct-sum minors forces a long induced path
or a large half-graph. Together with packing depth this gives exact
expected linear comparisons under the two exclusions. For binary
matroids excluding a fan suffices.

[Shifting the matching](notes/exchanges/SHIFTED_PAIRS.md) gives linear loss after
deletions in the disjoint-pair case on classes excluding one fan
and one staircase. It also bounds the height of ordered connected
partitions of a fundamental graph.

[Common prices on connected groups](notes/prices/STABLE_CONTACTS.md) give
deterministic linear preparation on classes excluding one fan and
one staircase. Outside a small exceptional set every unresolved
exchange must nest. Lean checks the finite colouring theorem.

[Fans and staircases](notes/prices/HALF_GRAPH.md) characterise the minor-closed
classes with bounded directed distance on matched exchanges. This
puts a constant bound on the size of a witness to incompatible
prices in these classes.

[Reading cap changes backwards](notes/prices/CAP_WINDOWS.md) bypasses the
finite-plane example. On every matroid a large remaining matching
of nonnested contacts must support ordered branching trees with
strictly decreasing upper bounds.

[Reusing earlier upper bounds](notes/prices/RECORD_CAPS.md) charges dense
graphs by triangular patterns around each target. A finite-plane
example forces many such charges for this decoder.

[Saving a rejected rank](notes/prices/WIRE_FORECAST.md) extends chronological
forecasts to reachability networks of arbitrary depth. Every cut
wire pays once across all targets. Linear-size bounded-depth
networks give linear comparison preparation.

[Two marks per timed path](notes/exchanges/MULTI_RESERVE.md) gives a sharp half
guarantee for disjoint marks. Keeping every path instead gives
independent layers with a geometric tail. Fully disjoint timed
paths can still carry rank at least the number of live tests.

[Reserve one vertex of each path](notes/exchanges/TIMED_PATHS.md) respects the
individual scan windows and gives independent representatives.
The resulting rank bound ignores conflicts between strong components.
A binary example rules out full disjointness within the windows.

[Credit the other side of a Hall obstruction](notes/exchanges/SCAN_CREDIT.md)
gives the minimum extra rank for a fixed scan. Six exceptions can
force linear rank in the earlier blocker lists while the revised
cost is zero. Large remaining costs require disjoint paths.

[Testing incompatible pairs in one scan](notes/exchanges/CONFLICT_SCAN.md)
allows cycles. A shared set of blocking labels costs its marginal
rank once. Sampling columns handles bounded competition even
when each competing column is arbitrarily large.

[Rematching with partial orders](notes/exchanges/DOT_REACH.md) changes the orders
for each Hall test. After k exceptions an acyclic graph of routes
between columns of height h gives at most (1+h)k lost pairs.
This also works with the unresolved edges of a transcript.

[Order windows for crossing dots](notes/exchanges/DOT_WINDOW.md) bound matching
loss by counting possible departures and arrivals separately in
each column. Two exceptions can create quadratically many new
reversed exchanges while the bound certifies zero crossing dots.

[Where new exchanges can appear](notes/exchanges/TWO_HOP.md) locates both
endpoints within two directed steps of a small set in the old
graphs. This gives linear matching loss for bounded full degrees
and bounded surviving component size on one side.

[Inserting matched labels into the scan](notes/exchanges/INTERLEAVE.md) saves
linear rank over placing them at the ends. Two spanning tests give
the exact minimum charge. At zero cost only local disagreements
can lie on an obstructing cycle alongside exterior labels.

[Matching outside a smaller problem](notes/exchanges/EXTERIOR.md) bounds the
remaining disagreement by placing matched labels on either side
of a scan. It removes the dense attachments at zero rank cost.

[Eight exceptions can force linearly many false pairs](notes/exchanges/SLOT_BARRIER.md).
Even cheap recursive rank splits and a choice of either direction
cannot rescue exact avoidance. The example has a perfect matching.

[Two positions per label](notes/exchanges/TWO_SLOTS.md) gives a matching bound
when the two orders agree on one shore. Choosing an order separately
for each obstruction helps, but a strongly connected binary example
defeats even that test.

[Count the other candidates too](notes/exchanges/WINDOW_SAMPLE.md) gives a linear
matching loss in the rank charges of arbitrary split leaves. Dense
cross-column exchanges can cost one even with unbounded cover size.

[Reorder a surplus test](notes/exchanges/SURPLUS_ORDER.md) bounds matching loss
by a feedback vertex set of three exchange graphs with precedence
constraints. Binary examples separate the bounds and exhibit cycles.

[Vary the candidates](notes/exchanges/SURPLUS_TEST.md) bypasses an unbounded
contraction cost. In auxiliary rank one at most four further pairs
are lost if all Y precede the mark, regardless of dependency depth.

[Match the prefix and keep its surplus](notes/exchanges/PREFIX_PIVOT.md) bypasses
long prerequisite chains at a rank cost for switching contractions.
In auxiliary rank one this gives loss at most four beyond the initial
reduction when the prefix switch preserves columns.

[Move the prerequisites of a mark first](notes/exchanges/PARALLEL_SPAN.md) charges
the minimum basis weight of the auxiliary matroid for dependency
depths. A long chain can cost nothing once its rank is covered.

[Pay for a mark or restart there](notes/exchanges/BATCH_SPAN.md) bounds matching
loss by a choice at each marked position. A loopless rank-one
auxiliary matroid now costs at most four additional pairs even
with arbitrarily many runs.

[Reordering across marks](notes/exchanges/MARK_SPAN.md) uses a rank-at-most-k
matroid to decide which labels can move earlier. It can recover
almost every pair when restarting gives zero, but a rank-one
example defeats the new rule in both directions.

[Rematching between greedy disagreements](notes/exchanges/RESTART.md) handles
arbitrary alternation when the average prefix imbalance at the
marked positions is bounded. A single mark can require changing
arbitrarily many partners.

[Testing entire rows in disjoint windows](notes/exchanges/ROW_WINDOW.md) gives
linear matching loss for a bounded number of passes, with arbitrary
row sizes and a separate penalty for misplaced labels.

[Recomputing the optima](notes/exchanges/REFIT.md) after deleting k labels leaves
at most 4k reversed-exchange components crossing the old partitions
across both graphs combined. This gives linear matching loss when
the recomputed components have bounded size.

[A single hole defeats cheap splitting](notes/exchanges/DENSE_SPLIT.md) gives a rational
example where every cheap tree retains a large leaf with different
minors. Dense exchanges give a separate matching rule for such leaves.

[Splitting at a rank cost](notes/exchanges/RANK_SPLIT.md) extends the strong component
argument to recursive cuts. A complete bipartite set of backward
exchanges can cost one unit, independent of its vertex cover.

[Strong components after deletion](notes/exchanges/SEED_COMPONENTS.md) share a rank
budget of k after k exceptions. Matching loss is linear for bounded
component size and for simple directed cycles of arbitrary length.

[Joint seeds](notes/exchanges/JOINT_SEEDS.md) give an exact test for the worst
disagreement of two greedy answers after any comparison transcript.
Lean verifies the hitting set and parallel closure characterisations.

[Making the last competitor lose](notes/exchanges/LATE_SUPPORT.md) bounds every masked
test on arbitrary exchange graphs. When one reversed graph is a
matching, bounded average late competition gives linear matching loss.

[Restoring deleted labels](notes/exchanges/RESTORE_TEST.md) lets us set matched pairs
aside without a common basis. For two surviving matchings, any large
loss requires many paths through bad pairs alone.

[Changing the common basis](notes/exchanges/MIXED_TESTS.md) reduces a logarithmic
test-cover lower bound to three tests on a binary family. A general
pivot criterion gives linear matching loss under a path condition.

[Testing two minors at the same basis](notes/exchanges/TRIANGULAR_TEST.md) gives linear
matching loss in the pair case at bounded average backwards degree.
Two such tests handle a binary family needing arbitrarily many
adjacent-swap orders. Lean verifies the rank bound.

[Adjacent swaps](notes/exchanges/ADJACENT_BUDGET.md) give O(k) matching loss at
bounded precedence height in the disjoint-pair case. A binary family
with two genuine optima needs arbitrarily many common orders but
only one adjacent-swap test order.

[Broken dots form decreasing subsequences](notes/exchanges/DOT_LAYERS.md).
Removing Z can disconnect at most λ(Z) pairs from any increasing
sequence of canonical dots across both graphs combined. Lean checks
the rank and connectivity argument.

[A binary interval construction](notes/exchanges/INTERVAL_FACTOR.md) shows the
logarithm is necessary if one basis is only checked on the paired
edges. It leaves the case of two true optima open.

[Charging broken pairs to ranks](notes/exchanges/PAIR_BUDGET.md) bounds the loss
after k deletions by O(k log(1+k)) for arbitrary orders when one
surviving reversed graph has maximum degree one. The bound is
independent of the promotion height.

[Promoting batches](notes/exchanges/BATCH_CELLS.md) gives a robust matching for
two arbitrary orders with loss at most 3kL after k deletions.
L is a dependency height bounded by the number of winner runs on
the disagreement set. Lean checks the coin argument.

[Robust disagreement matching](notes/exchanges/ROBUST_CELLS.md) tolerates k deleted
vertices at a cost of at most 3k pairs when one order puts its basis
first. A shared random cut also handles arbitrary low-connectivity
partitions. Lean checks the sampling argument.

[One matching inside two exchange partitions](notes/exchanges/DOT_CELLS.md) works
for **every matroid**. Each disagreement pair is connected by reversed
exchanges at both bases. The paths can differ. Lean proves this from
the rank axioms.

[Learning overlapping hidden partitions](notes/adaptive-tests/ADAPTIVE_BALLS.md) gives
expected **linear comparisons** for sparse transversal presentations,
sparse directed linkage networks and [sparse unions of bounded-size
strongly base-orderable matroids](notes/adaptive-tests/ADAPTIVE_BALLS.md#unions-with-strongly-base-orderable-operands),
even with exponential growth.
The proof uses symmetric exchanges and free structural computation.

[Choosing a proxy after comparisons](notes/adaptive-tests/SIX_PROXIES.md) costs exactly
one comparison per Vámos block for zero error. The same choice
works with six hidden inputs inside a larger submodular minimum.

[Routing through submodular tables](notes/adaptive-tests/LOCAL_TRANSPORT.md) extends the
sparse network bound to hidden variables and arbitrary local matroids.
Bounded-size union operands with O(n) incidences suffice, and slow
incidence growth gives linear comparisons.

[Padding repeated unions](notes/adaptive-tests/UNION_OBSTRUCTION.md) cannot produce Vámos
even by minors when every multiplicity is at least three. Arbitrarily
high multiplicities give exactly the minors of transversal matroids.

[Scaling matroid unions](notes/adaptive-tests/UNION_PILOT.md) gives expected O(n + P r/√d)
comparisons for the union of d copies of **any** matroid, with union
rank r, H = 1 + log* n and P = O(H log₂³(2H)). The bound also handles
mixtures, charging each winner according to its assigned type.

[Sampling whole blocks](notes/adaptive-tests/BLOCK_PILOT.md) permits private competition
and an arbitrary shared submodular cost. It gives linear comparisons
with bounded blocks and O(n/(H³ log₂⁸(2H))) shared bits, H = 1 + log* n.
The repeated-key solver also handles polynomially many copies in H
at the same comparison rate per key as for a single occurrence.

[Scaling capacities on random samples](notes/adaptive-tests/SCALED_PILOT.md) gives exact
optimisation in expected O(n + P Σ √f) comparisons for directed
networks, summing optimal path loads f on finite arcs only. Here
P = H log₂³(2H), H = 1 + log* n, up to constant factors. This gives
linear comparisons for n/P² job types with arbitrary eligibility.

[Greedy error under submodular minimisation](notes/adaptive-tests/PROJECTED_VARIATION.md)
never increases when replacing a local table. This gives several
bits per cut with unrelated groupings on different edges, and an
exact comparison bound for unions of overlapping matroids.

[One bit across each cut](notes/structure/SPLIT_WIDTH.md) charges the smaller of
the connectivity before and after a prefix, maximised over prefixes.
The charges add on a tree and give expected linear comparisons for
bounded width even when ordinary connectivity is unbounded.

[Changing resolution](notes/trees/RESOLUTION.md) charges interactions by rank
loss at each scale. It gives expected linear comparisons under a
summability condition on arbitrary matroid partitions, or on job
window lengths, and a related bound for matrix approximations.

[Safe releases](notes/projections/SAFE_RELEASE.md) preserve every prefix span after
deleting marked labels in a contraction. At prefix width two every
maximal safe release returns all obtainable winners. Independent
marks give doubly exponential decay of the live rank in this subproblem.

[Combining pair projections](notes/projections/RELEASE_FOLD.md) makes the two-thirds
step repeatable. Each surviving winner needs at most a third as
many released rows at hidden prefix width two. One projection
can still realise the whole pair union at width three, and can
fail at four even on two binary bases.

[Small row releases](notes/projections/RELEASE_WITNESS.md) certify two thirds of
the winners in one expected linear batch at hidden prefix width
two. An adaptive sampling inequality controls the release sizes
for arbitrary matroids.

[Joint error prices](notes/certificates/JOINT_PRICE.md) give an exact local test on
arbitrary comparison orders. On two binary bases, even fractional
contractions can miss a linear prediction gain on every subset.

[A rank bound on late rejections](notes/sampling/RANK_TAIL.md) makes the paired
reduction robust. Additive rank error e leaves at most 2h+84e
undecided labels after six small-error repairs.

[A symmetric rank table on pairs](notes/sampling/PAIR_KERNEL.md) lets two selections
settle three quarters of the labels. The remaining quarter can carry
an arbitrary balanced matroid. Even on ordinary lifted pairs, choosing
the sample after comparisons can beat every fixed sampling law.

[Correlated filters](notes/sampling/FILTER_COUPLING.md) separate the paid sample
from the rank analysis by coupling a different extension to each
label. Sampling pairs together gives a linear net gain on a family
where the ordinary independent filter loses at every rate.

[Single insertions](notes/sampling/MASK_BOUNDARY.md) certify additional losers
whenever two independent filters disagree on many labels. At the
paid endpoint one solved sample predicts every fresh sample with
sublinear expected error.

[Shared padding](notes/structure/SHARED_PADDING.md) transfers any prediction advantage
from two bases to arbitrary matroids with arbitrarily small loss, even
if almost every half is a basis. Together with [thinned repair](notes/repair/THINNED_SQUARE.md),
a penalty of 64/5 per error suffices for partial guesses.

[Two sampling policies](notes/sampling/TILT_PAIR.md) convert any fixed prediction
advantage on two-base matroids into a quadratic improvement in
certified progress. Repeated replay preserves bit decisions.

[Replaying experiments](notes/sampling/MASK_REPLAY.md) removes the restriction on
seeing the sample. At the sampling endpoint it yields fixed two-base
instances resisting every linear-cost membership predictor with
positive constant advantage.

[Paying for exact calls](notes/prediction/PAID_DENSITY.md) lowers the critical rank
fraction bound to 3/4 plus any fixed positive constant. At the
endpoint a random dual restriction has nearly fair winner marginals.

[Critical density](notes/prediction/CRITICAL_DENSITY.md) gives a uniformly dense
hard sequence if linear optimisation fails. Even an auxiliary problem
whose winners almost all lift cannot gain a linear rank excess.

[Noisy majorities](notes/sampling/NOISY_CORE.md) allow mistakes in a recursive
auxiliary problem. For restrictions the best expected score is
a distance to a transformed basis polytope at balanced rank.

[Nearly minimum covers](notes/certificates/PIVOT_DESCENT.md) cost expected linear
comparisons for fixed accuracy. A reference basis whose improving
exchanges have maximum matching size bounded away from full rank
by a constant fraction now suffices for a majority step.

[Balanced uncertainty](notes/cuts/PAIR_OVERLAP.md) separates the two parameters
on general transcripts. Any two answers share at least n/12 labels,
yet four possible answers give every label a win exactly twice.

[Auxiliary matroids](notes/pivots/IDEAL_CORE.md) can guarantee a majority even
when no contraction works in either direction. For ordered buckets
the best margin equals the minimum overlap of two possible optima.

[Majority in a contraction](notes/certificates/MAJORITY_CORE.md) gives a sufficient
condition for expected linear comparisons. In the smaller orientation
find a list covering the projected winners with more winners than
surplus candidates by a linear margin.

[Stopping at the error density](notes/repair/SAMPLE_POTENTIAL.md) gives expected
O(n + kL (1 + log₂ min(L,n/k))) comparisons for a single prediction.
A harmonic identity limits adaptive sample sizes in the empty-mask
recursion even on uniform matroids.

[Optimising the schedule](notes/adaptive-tests/RADIUS_SCHEDULE.md) gives matching upper
and lower estimates for the stopped recurrence and widens the graph
growth condition for expected linear comparisons.

[Stopping early](notes/adaptive-tests/ROUTE_TOLL.md) gives n · 2^O(√log₂(2H)) expected
comparisons for sparse matching and linkage networks, H = 1 + log* n.
This permits exponential growth and unbounded degrees.

[Switch networks](notes/adaptive-tests/BUTTERFLY.md) force exponential comparison graphs
at every growing accuracy scale up to order log n, even after a
small linear comparison budget. This holds for sparse job assignments
and simple subcubic spanning trees.

[Repair at increasing radii](notes/repair/RADIUS_REPAIR.md) gives expected linear
comparisons for matching and linkage networks with controlled growth.
The graph condition only concerns the original presentation. Each
recursive minor can use a larger radius.

[Hidden landmarks](notes/trees/LANDMARKS.md) give one linear comparison pass for
all distance scales. Outside one small exceptional set, unresolved
interval quota exchanges have short paths in the closure time tree,
even if they span many slots.

[Local prices](notes/trees/PRICE_BRIDGE.md) allow arbitrarily scrambled weights
on both sides of a nested exchange matching. One deterministic
transcript serves monotone price assignments on every interval.
[The enclosing spans](notes/trees/PRICE_SPAN.md) can still cost Θ(n log n) on
laminar quotas when the layout is fixed.

[Local peeling](notes/trees/LOCAL_PEEL.md) produces a sorted list for every
interval simultaneously. For exchanges only one endpoint needs
to be on the list. The other can lie anywhere in that interval.

[Deterministic chain joins](notes/trees/CHAIN_JOIN.md) certify almost all of
every monotone subsequence simultaneously in linear comparisons.
The local version limits disagreements on disjoint intervals even
when their relative order is arbitrary.

[Uniform first blockers](notes/certificates/UNIFORM_BLOCKER.md) cost Θ(n log log n)
expected comparisons in the worst case even on a fan with a fixed
optimum. The cover alone takes expected linear comparisons.

[Prescribed greedy matching](notes/certificates/ORDERED_MATCHING.md) recovers disjoint
exchanges in any public priority order. Decreasing prices give a
factor-two approximation at every cardinality budget. The required
order can itself encode sorting.

[Priced witnesses](notes/certificates/PRICED_WITNESS.md) avoid reporting first
pivots. For public prices the expected bill is at most 1+ε times
the maximum active matching price. Computing many covers together
costs expected O(n plus the sum of minimum cover sizes).

[Hidden blockers on coordinate lines](notes/adaptive-tests/AXIS_COVER.md) separate
adaptive suspension from choosing the suspension using one fixed
batch of extrema. On a binary family the costs are O(n) and
Θ(n log log n) comparisons respectively.

[Fresh tests](notes/certificates/MASK_COVER.md) let each row sample a different threshold
and neighbourhood. One scan gives a constant-factor approximation
to the cost of suspensions plus fresh failures. This removes the
auxiliary transversal solve from blocker menus with row allowances.

[Biased covers](notes/certificates/TICKET_COVER.md) allow an arbitrarily small
suspension budget without increasing the comparison bound. The
weighted scan has expected linear total live edges incident to
vertices arriving in their current dyadic time bucket. Finding
the first pivot of every victim can still require sorting with
extreme biases.

[Random greedy covers](notes/certificates/PIVOT_COVER.md) find a set meeting every
improving crossing exchange in expected linear comparisons. If the
largest disjoint family has size k, the expected cover size is at
most 2k. The row guarantee removes the sampled transversal solve
from threshold prediction.

[Random release tails](notes/prediction/RELEASE_TAIL.md) bound the probability that
one random contraction misses a whole set of winners. Short release
witnesses give predictions from noisy prefixes in the real order
or an exponential menu, without sorting any sample.

[Flipping one coin](notes/packets/PACKET_FLIP.md) replaces the worst-extension
packet error by the sum of expected errors on rounded orders of
the actual input. Under the old hypotheses it saves a factor log H
in the error term.

[The cutoff sweep](notes/rivals/WINDOW_SWEEP.md) charges every known comparison
simultaneously, with arbitrary offsets. It gives a lower bound on
information learned about the real basis using the cost of coupling
its full law to independent uniforms.

[Uniform random prefixes](notes/rivals/UNIFORM_WINDOW.md) can hide an arbitrary
optimisation instance. Even with exactly calibrated zero shifts,
the synthetic partner laws on all shallow minors can be exponentially
close to those for ordinary selection.

[The sharp growth rate](notes/rivals/LEAKAGE_RATE.md) for the ratio of maximum
group-cut connectivity to external threshold mass is Θ(4ᵈ/d^(3/2)).
Two groups in a binary matroid attain this within a factor of six.

[Bounded groups](notes/rivals/GROUP_LEAKAGE.md) with little external partner
probability under a uniform permutation have small connectivity
across every union of groups. This gives an exact expected linear
comparison algorithm when the external mass is sufficiently small,
with no restriction on the real input order.

[Partner pairs](notes/rivals/PARTNER_PAIRS.md) turn nearly certain synthetic
partners into real comparisons. If almost all labels can be paired
with total probability deficit o(n), taking the cheaper member
predicts all but o(n) membership bits in expectation.

[Calibrated random priorities](notes/rivals/CALIBRATED.md) reproduce any given
basis marginals. A bounded potential pays for changes in the graph
of threshold partners even when every priority offset is recalculated
after observing comparisons.

[Two-sided samples](notes/exchanges/PROFILE_BUDGET.md) contain an independent
thinning of the original error intervals, possibly stretched.
Completing the sample on one side pays its entire rank rectangle
count out of the decrease in the original count.

[Imperfect projections](notes/projections/PROFILE_DISTANCE.md) cost one interval
exception per missing winner. A two-copy scan proves the bound
simultaneously for all upward closed interval families, even those
chosen after seeing the merged basis.

[Thinning the rank profile](notes/exchanges/PROFILE_THINNING.md) couples every
release to one matching of errors. Merging m colour
projections removes at least a 1/m fraction of every prefix deficit
simultaneously, even when the answers overlap.

[Random contractions](notes/projections/LOCAL_RELEASE.md#fewer-colours-without-sorting-the-training-answer)
now need only max(b,f) max(4,⌈√f⌉) colours for linear expected
overhead plus ordinary minor solves of total size at most twice
the rank. Here f is the rounded per-error rate below. The shared
training answer never needs sorting.

[Releasing a small core](notes/repair/CORE_REPAIR.md) improves repeated-key
count repair to O(n + k H log₂²(2H) (1 + log₂ b)) expected
comparisons, where k is the total absolute count error,
H = 1 + log* n and b = ⌈log₂(2 + log₂(n+1))⌉. New outside winners
are charged once along a path of samples.

[Replacement orders](notes/entropy/PILOT_ORDERS.md) only need to preserve pilot
answers and the bracket tests on their exchange partners. This
can reduce the shared information from superlinear to linear
on the same input distribution.

[Pairwise separation](notes/entropy/ARROW_CUT.md) gives expected O(h(n+J))
comparisons when a hidden cut separates every uncompared pair with
probability at least 1/h on each order. J measures the information
shared by the two suborders given the cut. The cut can depend on the
order. The proof uses prediction with actual exchange partners and
one information budget for the entire repair tree.

**[Recover hidden blocks from earlier probes](notes/general/FLOOD.md).** On
arbitrary matroids the expected comparison bound is now
O(n H log₂²(2H)), H = 1 + log* n. Each successful probe helps
decode the next pass. Only exceptions need extra edges in the
message. This is a written proof with partial Lean verification.

[One-pass decoding](notes/general/ERASE_FLOOD.md) saves a factor log₂(2H)
under a bound on dependence between anchor replies. The decoder
can reconstruct the very replies where its forecasts failed.
Whether this helps on every input remains open.

**[Nominate or describe a smaller forest](notes/general/DENSE_SEAL.md).** For
H = 1 + log* n the general expected comparison bound improves to
O(n H² log₂(2 + log₂ H) / log₂(2H)). The written proof uses
nominations when many vertices have low internal degree and a
compressed description of connected dominating sets otherwise.
Lean verification is partial.

[Adaptive basis nominations](notes/adaptive-tests/PAIR_ORACLE.md) can require Θ(n)
oracle calls even when each returns all row minima, on tight orders
in both polarities. Ordinary comparisons solve the example in linear
time.

[Sharing basis descriptions](notes/prices/SHARED_PRICES.md) pays for the optimum
once across adaptive splits. With H = 1 + log* n, sparse internal
landmarks give O(n H log₂(2H)) expected comparisons. The earlier general
bound was O(n H²).

[Arbitrary branching](notes/structure/PORT_BRANCH.md) costs O(n (A + log₂(k+2)))
comparisons for slot substitution trees with local minor solver
rate A and slot-group connectivity at most k in each endpoint.
Binary endpoints always give k = 1.

[Large local matroids on a tree](notes/structure/PORT_TREE.md) give an
O(n (A + log₂(d+2))) comparison bound for local solver rate A
and at most d incident bits. This handles long chains of slot
substitutions without charging the forwarding volume.

[Depth of direct-sum packings](notes/cuts/PACKING_DEPTH.md) refines the
iterated-logarithm bound by combining low-connectivity cuts with
an order code that pays according to each block's size.

**[General iterated-logarithm bound](notes/general/SEAL.md).** A written proof
gives O(n (1 + log* n)²) expected comparisons on every order. Closing
components as outsiders arrive leaves logarithmic-size prediction
problems. A forest degree code hides which labels went together.
The same construction transfers expected linear bounds through
excluded direct sums without a line-length assumption. Lean
verification is partial.

**[Excluding repeated circuits](notes/prices/CIRCUIT_PRICES.md).** For any fixed
k and t, excluding t copies of a (k+1)-element circuit in direct
sum as a minor gives expected linear comparisons. We allow a range
of prices and handle exceptional exchanges by nomination. The
argument also gives a sufficient condition on a positive fraction
of the exchange neighbourhoods on general matroids.

**[Excluding independent parallel pairs](notes/prices/PRICE_CHAIN.md).** For every
fixed t, excluding the direct sum of t parallel pairs as a minor
suffices for expected linear comparisons. More generally a menu of
exp(O(n)) dual price vectors suffices for constant-error prediction.
The algorithm builds a sorted chain and pays only for rank guesses
on the labels it retains. The proof is partly formalised in Lean.

**[General expected comparison bound](notes/general/CHANNEL_RAMPS.md).** For every
matroid and input order the written argument gives an exact answer in
O(n log₂(2L)) expected comparisons, L = 1 + log₂ n. It uses
[noisy prefix observations](notes/channels/CHANNEL_SPLIT.md) and [adaptive stopping paths](notes/channels/STOPPED_PATHS.md).
Formal verification is partial. This and the [earlier square-root bound](notes/channels/BATCH_VARIANCE.md)
allow expensive structural searches and give no efficient total time guarantee.

**[Pay for prediction splits](notes/channels/CHANNEL_RETENTION.md).** The ramp
algorithm can retain Ω(T) labels in expectation when it predicts
at a split of entropy T. Exact small solves reduce the cost outside
the remaining split entropies to O(n log log log n). The
[spectral range test](notes/channels/CHANNEL_RANGE.md) shows that hardness at the
full log-log scale requires energy spread over many spectral scales.

**[Individual mask bits](notes/channels/CHANNEL_MARGINAL.md).** A second test
requires a large sum of marginal entropy drops in the costly case.
A private-pair example and a highly connected quota matroid have
identical prefix and winner laws and meet both spread conditions.

**[Adaptive stopping paths](notes/channels/STOPPED_PATHS.md).** The square-root bound follows
by using predictions at every level. Improving the local variance
exponent from 2 to α in [the epoch lemma](notes/channels/RANDOM_EPOCH.md) would give
O(n (log₂(2L) + L^(1−1/α))) expected comparisons.

**[Joint information at splits](notes/channels/JOINT_SPLITS.md).** Across the stopped
paths the total information gained about current answers is O(n log₂(2L))
bits, or O(n) after independent bit noise. A sufficient tail condition
gives an O(n log₂(2L)⁴) distributional predictor. A laminar example
with fair marginals and median splits violates the condition.

**[Erasing a donor row](notes/channels/DONOR.md).** A one-sided sampling inequality
for monotone submodular functions transfers [block switches](notes/channels/MASK_SWITCH.md)
to independent samples from the actual optimum's block marginals.
Recovering those subsets from comparisons remains open.

**[Finding splits with a maximum spanning forest](notes/pivots/PARTNER_CODE.md).**
The order can be recovered in linear comparisons when the total
component count across levels of a fixed sparse graph is linear.
A version for changing graphs charges for late and weak connections.
A separate distance test can use just the winners or prediction errors.

**[Comparing partners throughout a tree](notes/rivals/PIVOTAL_TREE.md).** O(n/τ⁴)
distinct pairs ever reach threshold probability τ under recursive
ordered splits. All fixed-radius neighbourhood orders cost linear
comparisons in total for fixed τ.

**[Frequent threshold partners](notes/rivals/PIVOTAL_GRAPH.md).** Linear rank loss
under independent rounding forces a linear matching of pairs with
constant synthetic pivotal probability. A sharp cubic bound pays
for separating partners across a tree of ordered splits.
[Comparing the pairs](notes/rivals/PIVOTAL_WINDOW.md) forces a linear cost increase
for compatible bases, for every possible outcome of that round.

**[Repeated greedy tests on hard priors](notes/rivals/PROBE_STABILITY.md).** Cheap
ordered splits must preserve the membership bits from every fixed
number of locally adaptive random-priority optimisations. A quadratic
score bound pays for changes across a tree of splits.

**[Filtering a menu of candidate bases](notes/prediction/MENU_FILTER.md).** Linear expected
comparisons suffice at affine dimension O(n / (log n log log n)) over
any field. A sampling profile also handles nonlinear dependencies.

**[Advancing packets](notes/packets/PACKET_SHIFT.md).** One partition into p groups
with the prefix property gives O(n + p log p log log log p) deterministic
comparisons. Sorted groups need O(n + p log p).

**[Probing interface bits](notes/structure/TABLE_PROBES.md).** The dependence on interface
width drops from exponential to logarithmic.

**[Submodular tables on trees](notes/structure/TABLE_RANK.md).** Deterministic linear
comparisons for bounded interfaces, including any fixed number of
ordered heaps with adjacent transfers. A strictly submodular bias
makes every sampled winner safe.

**[Dense merges with a small quota defect](notes/structure/CAPPED_MERGE.md).** Use
the two-heap solver to predict from an entire tree of approximate
merges and repair with progressively finer trees. Each merge can
choose its own polarity.

**[Two heaps with transfers](notes/heaps/TWO_HEAPS.md).** Three extreme runs
compress arbitrary paths. One-sided rounding gives deterministic
linear comparisons for the closure of singletons under direct sum,
truncation and dual truncation.

**[Repair at progressively finer accuracy](notes/repair/SCALE_REPAIR.md).** A
root-only connectivity profile suffices for linear comparisons.
This solves balanced trees of sublinear couplings on all orders,
including the recursive shuffled packets with arbitrary interleaving.

**[A limit of the hierarchy bill](notes/packets/PACKET_TREE.md).** Recursively
shuffled connected packets force an unbounded factor even after
optimising the hidden tree. Predicting the padding labels jointly
and verifying the resulting basis bypasses this obstruction.

**[Hidden hierarchies](notes/structure/HIDDEN_HIERARCHY.md).** Give different
components different unseen ordered cuts and pay once for the tree
description. Two ordered levels already escape an Ω(n log log n)
obstruction for the one-level weighted score.

**[Weighted gaps in hidden components](notes/pivots/CHECKPOINT.md).** Splitting
components before every median allows separate witness measures
inside each hidden block component. This escapes a [sorting penalty
for whole-block descriptions](notes/lower-bounds/SHUFFLE_BARRIER.md) even on highly
connected two-basis instances.

**[Hidden intervals without a stopping test](notes/pivots/PURE_VOLUME.md).** A
single median step after each bracket cut gives a pointwise bound
by partition surprise plus local stopping distances, even with
unknown unequal block sizes and arbitrary interval minors.

**[Stopping at hidden blocks](notes/pivots/BRACKET.md).** Arbitrary hereditary tests
on interval minors now permit expected O(n + L) comparisons with a
valid L-bit partition description. Keep the anchors and defer labels
that are likely to lie in easy intervals.

**[Encoding the whole recursion](notes/pivots/FORECAST_CODE.md).** A single
deterministic sort pays for the mistakes in a tree of rank forecasts.
This gives linear comparisons under the earlier power bound on just
the visited nodes. An alternative sufficient condition uses average
distance of a random half-sample from a basis across interval minors.

**[Predicting positions among pivots](notes/pivots/PREFIX_FORECAST.md).** An online
rank forecast pays for sorting pivots and locating every label. Small
independent rounding deficit and small prefix excess allow a growing
number of balanced slices in linear expected comparisons.

**[Pairing before seeing weights](notes/rivals/SLACK_GRAPH.md).** One weighted graph
respects every rank slack in both directions. Its mass is at least
the expected rank deficit of independent rounding. This yields
disjoint pairs at small expected distances in near-tight orders.

**[MST with a terminal check](notes/graphic/MST_RUNS.md).** Merge runs and audit
the boundary once using only group IDs and no further comparisons. The [packet implementation](notes/graphic/MST_PACKETS.md) compares only live maxima
and certifies survivors by graph reachability. Alternatively tabulate the bounded graph exploration
game to execute without an approximate queue.

**[Sampling hidden short explanations](notes/certificates/HIDDEN_SAMPLE.md).** A positive
fraction of outsiders with bounded hidden supports in a quotient of
sufficiently small linear rank loss suffices, given a suitable basis.

**[Two expensive endpoints modulo a hidden quotient](notes/graphic/HIDDEN_FRAME.md).**
Given a basis, suppose some quotient losing constantly many ranks
lets every outsider be spanned by cheaper rows and two more rows.
Expected linear comparisons suffice, without a representation or the
quotient. One algorithm uses two minimum spanning forests.

**[Suspending with known predecessors](notes/certificates/CONTEXT_SUSPEND.md).** Different
rows may have different hidden sets of cheaper alternatives. It
suffices to bound how many can win together under the transcript,
even when each set is independent and every label can still win.

**[Suspending flats](notes/certificates/FLAT_NOMINATION.md).** A reference basis with
many rows of bounded improving rank suffices for linear comparisons
if available cheaply on every instance. The rows can be dense.

**[Spanning the true comparisons](notes/batches/ACTIVE_SPAN.md).** For any auxiliary
matroid on comparison cells, expected O(n + r) comparisons find a
basis of the true cells of rank r. This gives all improving components
at any reference basis and the finest prefix split over a field in
expected linear comparisons. Neither guarantees small blocks.

**[Discovering independent selections](notes/projections/PREFIX_BLOCKS.md).** On two
bases, expected linear comparisons suffice if contracting each prefix
of one leaves a sum of uniforms on a fixed unknown partition of
the other. Arbitrary proposed partitions give a computable error bound.

**[Unordered batch insertion](notes/boundaries/CIRCUIT_BIRTH.md).** Given the optimum
on U, one summary answers all keep, contract and delete choices on C.
Its expected comparison cost is linear when components on C stay
bounded along the actual U prefixes. [Arbitrary induced graphs](notes/boundaries/INDUCED_GRAPH.md)
can arise among untouched labels even in planar graphic matroids.

**[Certifying a sorted subset](notes/entropy/CHAIN_SANDWICH.md).** With u unsorted
labels, 3Du comparisons leave at most u/D known exceptions on the
chain. One ordinary minor suffices. This improves the total size of
the random projection solves from 2q to at most (1+1/D)q for any
fixed positive integer D, independently of the training rate.

**[Local projections](notes/projections/LOCAL_RELEASE.md).** For sufficiently many random
colours, all projected answers together cost expected linear overhead
plus ordinary solves on minors of total size at most twice the rank.
A shared repair allows repeated keys and arbitrary predictions.

**[One projection predicts many](notes/projections/CROSS_RELEASE.md).** One training
solve and the two-row search miss at most a cubic fraction of the
union rank in expectation at small test bias. A common filter charges
for total misses across a random partition of the rows.

**[Two extra releases](notes/projections/PAIR_ENERGY.md).** After one exact random
projection the pair solver covers all three-row witnesses touching
the sample. A second-moment overlap criterion for arbitrary matroids
now suffices at twelve times the previous threshold.

**[Linear two-row projections](notes/projections/TABLE_ROUTE.md).** For any matroid,
expected O(n) comparisons find the union of all one- and two-row
projection answers. Including the basis among the candidates yields
certified winners. A tree stores first differences implicitly and
supports batched longest-prefix searches on external rows.

**[Repeated-key prediction and repair](notes/batches/LABEL_SQUARE.md).** Fixed-height
laminar quotas take expected O(n+r) comparisons on n keys and rank r
with arbitrarily many occurrences. The repair reduction applies to
any matroid given a sufficiently accurate basis predictor.

**[Batched selection](notes/batches/BATCH_SELECTION.md).** Overlapping multiset
queries requesting K occurrences in total from n keys take expected
O(n log(2+K/n)) comparisons. [Selection barriers](notes/lower-bounds/SELECTION_BARRIER.md)
show that one fixed batch needs quadratic quota to predict most
winners on a binary family. Boundedly many batches with linear quota
cannot expose short certificates on a positive fraction in general.

**[Repeated labels](notes/graphic/LABEL_FILTER.md).** For a multigraph or frame
matrix with n weight labels and rank r, expected O(n+r) comparisons
find the canonical optimum, regardless of the number of occurrences.
[Adaptive terminal graphs](notes/projections/PATH_WITNESS.md) on O(n) vertices can
therefore be dense. Preparing them to report a positive fraction
still requires unbounded rounds of linear-budget set extrema.

**[Two spanning forests](notes/graphic/SPLIT_FOREST.md).** Linear comparisons
recover all pair winners for bounded-alphabet tables whose split
crossing graphs have bounded degeneracy. This includes the balanced
tree. Any fixed universally sound terminal graph needs quadratic
size to report a linear fraction on the median selection problem.

**[Sampling one endpoint](notes/projections/ROW_STARS.md).** A single projection and
one nomination batch cover every two-row witness touching the sample.
On a hardest prior, even adaptively chosen samples face a logarithmic
coverage bound. Balanced and comb trees separate the two behaviours.

**[Descending probes](notes/batches/RARE_PROBE.md).** For m = O(n) arbitrary
lists and exp(O(m)) records, O(n + m(1+log* n)) expected comparisons
suffice. All batched extrema together cost O(n). An integer potential
charges both the failed probes and the lost forecasts.

**[Probing unsorted lists](notes/batches/PREFIX_PROBE.md).** Search public lists
for prefixes with at most d exceptions, covering safe forecasts from
an exponential menu. Shared sequence intervals give a linear bound.
Arbitrary lists cost O(n s log(2+s)) for s = 1 + log* n. The matroid
application still needs enough exchanges in the forecast prefixes.

**[Sorted subsets predict membership](notes/prices/CHAIN_PROBE.md).** Given any
sorted subset C, bn further comparisons leave at most 4n/b membership
disagreements on C between any two completions. A hard prior must hide
the order of every linear-sized subsequence even selected in hindsight.
Different sorted lists per label also work under an exchange coverage
condition.

**[Hidden ordered corrections](notes/lower-bounds/HIDDEN_CHAIN.md).** A menu of exp(O(n))
ordered subsequences suffices for linear comparison prediction if
one correctly orders the mistakes of a reference set. No membership
information about the hidden list is needed. On a hard sequence even
the order of the true winners given their identities must have entropy
Ω(Rn) at record rate R.

**[Arbitrary paths after linear preparation](notes/lower-bounds/PATH_HALVING.md).**
On every matroid and after any linear comparison transcript, bounded
actual certificate length suffices for exact expected linear search
under the promise. Without a promise we can limit errors to the
number of long proofs plus an arbitrarily small fixed fraction.

**[Two tests per sweep step](notes/lower-bounds/BAND_SWEEP.md).** Bounded-length
paths in any sparse comparison graph now suffice for linear
comparisons with short claims. This includes conflicts represented
by overlapping rectangles of linear total incidence.

**[Sorting selected neighbourhoods](notes/lower-bounds/LOCAL_SORT.md).** A linear
shared list of direct conflicts suffices even with unrestricted
graph minors. Interval rows allow dense conflicts.

**[Pooled proofs through graph minors](notes/lower-bounds/REACH_CLAIMS.md).** Short
actual certificates suffice up to an arbitrarily small error fraction
when the comparison graph excludes a fixed clique minor. The matroid
is arbitrary. The proof samples both ends of directed paths.

**[Pooled search on sorted chains](notes/lower-bounds/CHAIN_CLAIMS.md).** Deterministic
linear comparisons answer a linear number of arbitrary monotone
questions on constantly many sorted lists each. With incomplete
proofs we can limit extra mistakes to any fixed positive fraction.

**[Short proofs and a two-chain obstruction](notes/lower-bounds/SHORT_COVER.md).**
Shared tests compress to one batch costing O(n(1+d)) expected
comparisons for total opposing list length d. Two comparisons of
advice per outcome alone still permit a logarithmic adaptive
set-extrema lower bound for a single graphic target.

**[Hiding exchanges from adaptive extrema](notes/adaptive-tests/HIDDEN_EXTREMA.md).**
A binary example needs Θ(log n) set minima or maxima to distinguish
orders that differ on linearly many winners in expectation. Revealing
the hidden shift cuts this to one comparison.

**[Agreement on adaptive batches of extrema](notes/adaptive-tests/EXTREMA_PACKING.md).**
A hard prior would hide linearly many disagreements while keeping
each fixed bounded-round test of set minima and maxima exponentially
likely to agree. A binary example limits single-query tests.

**[Adaptive partner lists](notes/trees/ADAPTIVE_PACKING.md).** One coupling on
a hard prior must hide linearly many exchanges from every tester
using linear expected comparisons, even with exponentially long
partner lists in the record rate.

**[Packing feasible exchanges](notes/exchanges/EXCHANGE_PACKING.md).** A hard prior
would admit two coupled orders with linearly many different winners,
yet every low-entropy comparison graph catches few of their matched
exchanges. Lists of possible partners must be exponentially large
in the graph budget per label.

**[Graph directions at entropy cost](notes/entropy/STAR_ENTROPY.md).** For arbitrary
requested comparisons of joint entropy H we now get O(n + H) expected
comparisons. This allows exp(O(n)) adaptive scripts per minor.

**[Learning arbitrary edge directions](notes/entropy/GRAPH_ENTROPY.md).** Joint
entropy H of any requested comparisons gives an expected bound of
O(n + H log log(n+4)). This allows arbitrary sets of edges hitting
large possible-exchange cliques.

**[Learning runs from advice](notes/boundaries/RUN_ADVICE.md).** Consecutive blocks
with bounded forbidden witnesses cost O(n + H) expected comparisons
when a correct block description has entropy H. This includes all
cross-colour comparisons and breaking large possible-exchange cliques.

**[Ordered buckets from unreliable advice](notes/entropy/BUCKET_ADVICE.md).** A menu
of exp(O(n)) ordered partitions with one within h label deletions
gives certified buckets on all but 16h labels in expected linear
comparisons. Exact quantiles also combine low coarse-order entropy
with high internal entropy on arbitrary matroids.

**[A depth barrier for posterior learning](notes/prediction/AFFINE_ORDER.md).** A binary
example with fair membership bits needs (1+o(1)) log₂ log₂ n depth
for a constant learning rate. Exact recovery on these promised orders
costs (1+o(1)) log₂² n comparisons.

**[Transport between two bases](notes/cuts/MASK_TRANSPORT.md).** Gaussian prices
pay for a whole pairing of the disagreements. This allows poorly
separated labels in the local cut algorithm.

**[Gaussian mask prices](notes/cuts/GAUSSIAN_CUT.md).** For arbitrary matroids,
the cost of splitting an equal-count layer into cells falls from a
logarithmic factor to O(√log k) for k masks. A minimum signature
distance of order log k gives a constant factor.

**[One cut predicts every release](notes/cuts/RELEASE_CONTEXT.md).** A single random
cut gives a direct sum with expected worst release error at most 8K.
The sufficient mean cut cost fraction is now any fixed κ < 1/324.

**Main question.** Can we find a minimum basis of every known
matroid in expected O(n) weight comparisons on every input?
Still open here, including for binary matroids. Sorting gives
O(n log n). We have no superlinear lower bound for unrestricted
algorithms. Except where time is explicit, structural work is free.
No priority claim is intended.

**[Bounded-degree preparation conjecture](notes/exchanges/SWAP_COMPONENTS.md#bounded-degree-preparation-conjecture).**
Using expected O(n) comparisons, expose a constant fraction of labels
with only a bounded number of possible exchange partners. This is
equivalent to the main question even with progress only in expectation.

## Results to lead with

**[Splitting a random minor](notes/rivals/RELEASE_GAP.md).** Two endpoint rank
defects bound the membership errors from splitting before a release,
independently of the number of weight intervals. On a hypothetical
hard sequence, even Karger filter decisions agree up to o(n) expected
errors between the global and sliced computations.

**[What every cheap split must preserve](notes/rivals/HARD_SPLITS.md).** Failure
of the conjecture would force a sequence of hard priors on which
every cheap partition into local matroid problems with o(n) expected
bit errors preserves rank density, answer entropy density and the
distribution of membership probabilities. Disjoint unions of blocks
share only o(n) bits about their answers given the preparation.
This yields a test using pivot probabilities alone.

**[Shared sample repair](notes/repair/SQUARE_REPAIR.md).** Given any prediction
with k wrong membership bits, exact recovery takes expected
O(n + k log n (1 + log log n)) comparisons. One random minor supplies
both filters and keeps the total child error at most 2k. With fresh
predictions, n/24 expected misses for a rank-sized guess suffice
for exact expected linear comparisons.

**[Halving cell connectivity](notes/cuts/CUT_DECAY.md).** After a maximum cut,
the maximum residual cut values after deletion and contraction sum
to at most the original value, even maximising over which side to
keep separately. A mask layer of budget s has a direct sum minor
after removing O(s log log(s+3)) cells by mixed deletions and contractions.

**[Random mask prices](notes/cuts/MASK_PRICES.md).** For arbitrary matroids
the number of cells on which two bases have different counts is at
most six times their combined mask slack. Solving only cells of size
at most b gives at most 2L + 12b S wrong membership bits, independently
of the number of masks.

**[Additive refinement for every matroid](notes/cuts/ZERO_FIRST.md).** Group by
decreasing membership count and break ties lexicographically with
zeros first. One solve per cell gives a basis missing at most the
sum of the guessed slacks. [Lean](LinearMatroid/ZeroFirst.lean)
proves the bound for the recursive cell scans. This gives K ≤ 2s
in each layer. [Interpolation](notes/cuts/MASK_INTERPOLATION.md) also allows
ones first over any field. Good cheap guesses remain the obstacle.

**[Menus of imperfect nominations](notes/certificates/BLOCKER_MENU.md).** It suffices
to list exp(O(n/log n)) bases with one having O(n) improving
exchanges. More generally the rows can come from different bases.
A noisy threshold scan and one sampled transversal solve handle
unknown blockers even if every proposed minimum is wrong.

**[Unreliable order promises](notes/repair/ORDER_REPAIR.md).** A linear solver
for all extensions of a guessed partial order can be simulated after
covering its inversions. A small expected fraction of exceptional
labels or a list of exp(O(n/log n)) promises containing a true one
suffices for the universal reduction.

**[Covering the valid comparisons](notes/certificates/THRESHOLD_COVER.md).** A sampled
transversal solve gives a vertex cover and a prediction per reported
row. The expected number of errors is bounded by the matching size
on wrong rows divided by the sampling probability. This permits
guessed predecessor sets with a small cover of incorrect inequalities.

**[Two-comparison certificates](notes/lower-bounds/PAIR_CERT.md).** Finding them already
encodes arbitrary graph threshold tests at rank six. Ordered targets
or bounded triangular length give linear bounds. [Representative
lists](notes/lower-bounds/PAIR_CERT.md#one-list-of-representatives-for-every-prefix)
extend the latter to arbitrary set families.

**[Finding every one-comparison certificate](notes/lower-bounds/REDIRECT.md).** Two batches
of set extrema find all labels decidable by one additional true comparison
on the actual input. A directed cycle test gives the exact worst-case
progress from the transcript.

**[Mixing directions label by label](notes/boundaries/MIXED_PEEL.md).** If L and W are
the worst-case comparison certificate sizes for losing and winning,
∑ min(L,W) comparisons suffice deterministically. A connected example
has a linear mixed estimate and quadratic estimates in both separate
directions.

**[Connected neighbourhoods](notes/exchanges/SWAP_LINK.md).** The possible partners of
each label form a connected graph if nonempty. Triangle-free instances
reduce to disjoint pairs. A single decision costs at most the tree-depth
of its neighbourhood.

**[Ignoring interleavings](notes/cuts/LOCAL_CUT.md).** For a fixed block partition,
the best worst-input expected prediction error using only within-block
comparisons is between K/2 and K, where K is maximum connectivity
over unions of blocks. A locally maximal cut and one minor solve per
block suffice for the upper bound. After adaptive comparisons,
[disjoint windows can miss nested uncertainty](notes/cuts/WINDOW_GAP.md).

**[Searching many block partitions](notes/prediction/CONTEXT_MENU.md).** One sorted
sample tests exp(O(n/log n)) plans, each with arbitrarily many cuts.
The expected comparison cost is linear if one plan has mean cut cost
O(n/(log n log log n)). The returned plan can have arbitrarily small
constant expected cost as a fraction of n. [A cut entropy
criterion](notes/prediction/CUT_ENTROPY.md) permits linear cut costs and achieves
additive εn accuracy when the plan and a random cut answer together
take O(n/log n) bits to describe.

**[Random cuts choose local contractions](notes/prediction/CROSS_CONTEXT.md).** For
any basis and block partition, two cut solves and one minor per
block give at most 8K expected misses, where K counts expected
exchanges across a random directed cut. The cut solves fit the
linear comparison recursion for K ≤ n/4096.

**[One fixed batch of set extrema costs sorting](notes/adaptive-tests/EXTREMA_SHADOW.md).**
Even approximate prediction on binary matroids can require Ω(n log n)
comparisons when decoding from predetermined set extrema, individual
verification flags or ordered prefixes. The report computation can
share comparisons and adapt freely.

**[Adaptive thresholds for large lists](notes/prediction/THRESHOLD_LIST.md).** One
sorted sample plus adaptive outsider comparisons handles lists of
exp(O(n/log n)) possible optima in linear comparisons to any fixed
error fraction. A failing sequence of record priors would require
optimum entropy ω(n/log n).

**[Inversion matching](notes/exchanges/INVERSION_MATCH.md).** For any two weight
orders Lean pairs the lost winners bijectively with gained winners
that reverse their order. Few pairs crossing a small neighbourhood
give a sufficient condition for informative local comparisons.

**[Quadratic one-batch prediction](notes/adaptive-tests/SHIFT_PAIRS.md).** Binary matroids
on two bases can hide a translation matching. Even a free a-bit
choice of batch can require Ω(n²/(a+1)) expected comparisons to
predict a rank-sized set with at most n/96 expected misses.

**[Two-row projections are table refinement](notes/projections/ROW_SPLIT.md).**
Computing the union on arbitrary matroids reduces to the same
problem on rational representations supplied as two bases.
[Default nominations](notes/projections/TABLE_ROUNDS.md) give linear expected cost
for bounded Littlestone dimension, also [mixed with low-rank
columns](notes/projections/MIXED_TABLE.md). A fixed list of pair witnesses can still force sorting.

**[Worst-order linear versus average-order sorting](notes/interleavings/SPARSE_NOISE.md).**
The same binary matroids on two bases admit expected linear
optimisation on every order yet require Ω(n log n) comparisons
for grouped projection reports on random orders, even with
n^(1−ε) bits choosing the plan. A sparse perturbation lemma for
arbitrary binary matrices supplies the upper bound.

**[Advice and grouped answers](notes/lower-bounds/MENU_BARRIER.md).** Let h be the bits
choosing the projection plan plus log₂ of the largest group size
plus ceil(log₂ n). For any sublinear h, determining just the union
per group with linear expected coverage costs Ω(n log(n/h)) on
binary examples under uniform random orders.

**[Sorting lower bound for fixed laminar projections](notes/interleavings/BRANCH_BARRIER.md).**
On binary examples every safe laminar quotient on either side has
rank O(n^(2/3)). Determining a fixed family's individual answers
covering Ω(n) labels in expectation costs Ω(n log n) comparisons
even on uniform orders and with comparison sharing. Adaptive choice
of projections and computing only the union remain outside this bound.

**[Largest safe nested quotas](notes/structure/CIRCUIT_QUOTA.md).** A shortest path
calculation optimises all quotas simultaneously for any prescribed
batches. This extends paired lifting to slices containing Dₜ₋₁ when
Dₜ is excluded.

**[Lifting paired minors](notes/structure/PAIR_TOWER.md).** Without a minor of two independent parallel pairs, two nested solves certify P winners and P losers in linear comparisons, where P is the height of the cyclic flats.

**[Two unavoidable paired minors](notes/structure/PAIR_STAIR.md).** For arbitrary
matroids, excluding both an h-pair nested staircase and a direct sum
of t parallel pairs gives deterministic O(nht) comparisons. This
characterises bounded paired size on minor-closed classes.

**[Packing by a repeated flat](notes/structure/FLAT_PACKING.md).** Excluding direct sums
preserves linear comparison bounds within any minor-closed class excluding
a fixed long line or its dual. This includes every fixed finite field.
The proof uses rank alone and gives explicit bounds. Lean checks the
one-step split and simultaneous preservation of a left slice.

**[Repeated binary obstructions](notes/structure/BINARY_SPACERS.md).** Linear comparison
bounds for binary classes excluding individual minors extend to excluding
their direct sum. In particular, deterministic linear comparisons suffice
when both a fixed direct sum of Fano planes and a fixed direct sum of
dual Fano planes are excluded. The argument uses the regular solver
and a binary packing lemma. Lean checks the local elimination algebra
and recursion tail.

| Problem | Result | Evidence and limits |
|---|---|---|
| [Combining k ranks](notes/boundaries/CHAIN_PIVOTS.md) | Deterministic O(kn) additional comparisons given k auxiliary greedy bases whose rank functions have pointwise minimum equal to the target rank | Includes cyclic flats covered by k laminar families. Written proof, Python implementation and Lean cost lemmas. |
| [Laminar quotas](paper/selection.pdf) | Deterministic elementary selection in 35n comparisons, including lower and upper quotas at a feasible fixed size | Written proof and [executable Lean solver](notes/heaps/DIRECT.md) with a proved oracle counter. The older [decision-tree result](FORMAL.md) for upper quotas has a larger constant. |
| [Shy double-ended meldable heaps](notes/heaps/TWO_SIDED.md) | All three final sets in 70n comparisons | Destructive melds, no order of deletions. [Soft-heap alternative](notes/heaps/SOFT_TWO.md) uses first reports, with no lifetime corruption budget. |
| [Total work](notes/heaps/RAM.md) | Linear on explicit trees in the paper's RAM model | Lean bounds hand-assigned charges. Direct addressing is a modelling assumption. Building the tree from arbitrary predicates is separate. |
| [Online Sync Heap](notes/heaps/MELD_SYNC.md) | Destructive meld in O(n + d log(1+k)) total time for d silent delete-min requests and k observations | The [original paper](https://arxiv.org/pdf/2608.07134#page=4) suggests meld. Lean verifies costed forest histories and a matching worst-case comparison family using zero melds. No decrease-key or persistent sharing. |
| [DAGs](notes/heaps/DAG.md) | Compatible splits reduce to the quota solver | Incompatible supports permit instances where the best sum cannot be inferred from element order. This is a worst-case obstruction, not a classification of individual quota assignments. |
| [Random pivots](notes/heaps/PIVOTS.md) | Tight Θ(n min(h, log n)) worst expected comparisons at depth at most h | For fresh uniform pivot scans. The balanced construction defeats both orientations. Lean verifies the accounting under structural hypotheses. |

The fourth independent review examined revision 64d785a, before online
meld and the pivot results. It checked statements, counters on examples
and builds, and explicitly excluded the manuscript and priority. Its
main caveat applies to the current solver too. An instrumented count
does not by itself prove that every oracle access was charged.

## Towards arbitrary matroids

* **[Frozen inversions](notes/packets/PACKET_FREEZE.md).** Exact expected O(n + e log² n)
  comparisons after one bounded-width-factor packet preparation with
  e hidden exceptions. This supersedes the following two bounds. Lean
  checks the probe counts and local potential update.

* **[Tapered packet votes](notes/boundaries/TAPER.md).** With bounded layer width factor
  and O(n/log³ n) hidden exceptions, exact expected O(n(1 + log log log n))
  comparisons after preparation. The live error potential pays for
  crossing mistakes. Lean checks the local accounting.

* **[Chain pivots with hidden exceptions](notes/boundaries/NOISY_PIVOTS.md).** The
  packet prefixes only have to approximate the actual optimum. With
  bounded width relative to packet size and O(n^(1−δ)) unknown wrong
  bits for any fixed δ > 0, sampling whole chains and repairing gives
  exact expected linear comparisons.

* **[Chain pivots](notes/boundaries/CHAIN_PIVOTS.md).** If every antichain has a
  subset of relative size 1/q on which winners always form a prefix,
  O(n (1 + log q)) deterministic comparisons suffice. In particular
  this removes the logarithmic overhead from the next result.
* **[Many rank functions](notes/packets/SIGNATURE_PACKETS.md).** Given k auxiliary
  optima with pointwise minimum rank equal to the target, the remaining
  expected comparison cost is O(n (k + log log(n+2))). Packet lengths
  encode an exact candidate among exponentially many.
* **[Peeling cliques](notes/boundaries/CLIQUE_PEEL.md).** A minimal deficient ideal
  gives one loser by a maximum over a clique of possible exchanges.
  Bounded clique number suffices even with quadratic edge count.

* **[One selection per component](notes/boundaries/FRONTIER.md).** Equal rank increments
  for coavailable labels within a possible-exchange component are
  necessary and sufficient. The criterion extends the two-rank result
  and gives a comparison test on mixed components.

* **[Minimum of two ranks](notes/boundaries/TWO_RANKS.md).** Two unordered relaxed
  optima plus disjoint selections suffice if their ranks have pointwise
  minimum equal to the target rank. In particular two laminar families
  covering the cyclic flats suffice, regardless of switching frequency.

* **[Switching solvers](notes/repair/RUN_REPAIR.md).** Median repair costs linear
  comparisons times one plus the entropy of solver run lengths along
  the true prefix order. Random pilot prefixes give a noisy variant.

* **[Combining local solvers](notes/heaps/ANCHOR_CHAIN.md).** Between anchors
  comparable with every cyclic flat, solve arbitrary disjoint factors
  independently, then combine their unordered answers in 35n comparisons.
  One selection per block can prune competing chains of cyclic flats.

* **[Median repair](notes/sampling/MEDIAN_REPAIR.md).** Improves the height dependence
  to O(n log(h+2)). Only distinct rank gaps on cyclic cores of actual
  prefix closures need count. Neither the prefix order nor h is required.

* **[First failure of a relaxation](notes/structure/CYCLIC_SPLIT.md).** Deterministic
  O((1+h)n) comparisons when the cyclic flats omitted by a laminar
  family have inclusion height h. Each failure permanently settles
  a whole flat. The bound extends to rank gaps of other relaxations.

* **[Laminar relaxation](notes/heaps/LAMINAR_SCREEN.md).** Rank quotas on a chain
  give the exact maximum number of real winners in any target set
  consistent with the relaxed answer. Bounded nullity of that answer
  suffices for exact expected linear repair despite linear membership error.

* **[Overlap of random projections](notes/projections/RELEASE_OVERLAP.md).** One sample
  solve and one batch of nominations expose many certified winners
  when independent projections overlap little. Nested filtering pays
  for the sample with O(p log(1/p) n) expected recursive size.

* **[Nominations behind unknown blockers](notes/certificates/TRANSVERSAL_NOMINATION.md).**
  Sampling rows and solving one low-rank transversal matroid uncovers
  many distinct minima when deleting a small hidden set would do so.
  Flat complements may come from arbitrary unrelated bases.

* **[Changing reference bases](notes/prediction/WITNESS_RUNS.md).** Winner and loser
  predictions may use a fresh basis at every step. The error bound
  counts runs of deletions on a hidden cover, or the rank released.
  One binary example attains the bound with a single covered label.

* **[Provisional exchanges](notes/exchanges/PIVOT_PLAN.md).** A plan predicts one
  winner per pair with at most three mistakes per vertex covering
  failed comparisons, even when many steps depend on that vertex.
  All steps can be tested with one batch of set extrema.
  [Committing to the reference too early](notes/prediction/PIVOT_COST.md) forces
  Ω(n log n) comparisons for positive linear plan score even on
  a uniform matroid, and even on connected laminar examples with
  nearly equal prefix ranks.
* **[Shuffle cuts](notes/exchanges/SHUFFLE_CUT.md).** One auxiliary optimum splits
  every interleaving of the same two colour orders into independent
  minors. An auxiliary basis missing k winners costs at most 2k
  target mistakes. This processes rectangles without listing pairs.
* **[Rectangular rank matching](notes/exchanges/RANK_PROFILE.md).** Matching outsiders
  to rows by prefix ranks gives a parallel algorithm using expected
  O(n(1+h)) comparisons for improving pairs of nesting depth h. Every
  round settles its exchanged endpoints permanently.
* **[Projection union bound](notes/projections/PAIR_PROJECTION.md).** All projections
  onto at most t rows together select at most tP distinct outsiders,
  where P is the largest paired minor size. This bounds batch repair
  for arbitrary representations and abstract matroids.
* **[Smallest paired extension](notes/pivots/PAIR_ENVELOPE.md).** An n-element
  matroid with largest paired minor size P embeds in exactly n−P pairs
  at minimum. Arbitrary orders on paired matroids suffice in general.
* **[Reciprocal exchanges](notes/structure/RECIPROCAL_WIDTH.md).** Median recursion
  takes O(n log(1+w)) comparisons for w disjoint optimal exchange
  intervals at most. Its worst possible interval count is exactly the
  largest paired minor size. [Batch reciprocity](notes/certificates/MUTUAL_BATCH.md)
  extends random-release counting to all batch sizes.
* **[Undoing swaps](notes/certificates/MUTUAL_RELEASE.md).** Expected unresolved edge
  count equals a sampling factor times the expected number of reciprocal
  swaps. Only those swaps need the quadratic bound at equal rates.
* **[Unequal release](notes/certificates/UNEQUAL_RELEASE.md).** A constant fraction of
  sampled rows surviving in expectation suffices when rows are sampled
  much more sparsely than outsiders. Low rank pays for the sample solve.
  This can work even when 95% of sampled rows change.
* **[Random release and sparse rows](notes/certificates/FREE_ROWS.md).** It suffices to
  choose a reference basis whose optimum after independent p-release
  changes by O(p²n) exchanges at a sufficiently small constant scale.
  A single sample solve exposes sparse rows after suspending few labels.
  Finding such a basis on arbitrary two-basis inputs remains open.
* **[Improving cuts](notes/exchanges/IMPROVING_CUTS.md).** Solve projected blocks of
  any reference basis independently. The number of mistakes is bounded
  by a maximum matching of crossing improvements. [Matrix completion](notes/layouts/ORDERED_MATRIX.md)
  extends this to comparisons between represented matroids.

* **[One sorted sample](notes/sampling/SHARED_SAMPLE.md).** With expected linear
  comparisons one can select from exp(O(n/log² n)) approximate
  predictions of radius O(n/log² n) to any fixed positive error
  fraction. This rules out low answer entropy on hard priors.

* **[Hardest priors](notes/prediction/RECORD_RATE.md).** On a counterexample sequence,
  O(n) comparisons plus exact calls of total size o(n) cannot even
  produce a list of L bases hitting radius k with constant probability
  when L(k+1) = o(n). This combines posterior learning with repair.

* **[Tree-structured candidate families](notes/prediction/CHOICE_TREE.md).** One sorted
  list of at most s−1 deciding labels per node with s states can handle
  exponentially many candidates. With all bases this summary must
  include the entire live set at every cut.

* **[Batched duels](notes/prediction/DUEL_BATCH.md).** For every matroid a list of L bases
  with one within k exchanges of optimal yields a prediction within 9k
  in O(n + L(k+1) log(k+2)) expected comparisons. Thus O(n) candidates
  suffice at fixed radius, including exact repair under this promise.

* **[Approximate lists](notes/prediction/LOCAL_LIST.md).** Two projected matroids give
  exact minimum errors consistent with a local comparison order.
  [Seed sets](notes/prediction/SEED_ORDER.md) characterise when the two predictions
  can be distinguished. [Sampling](notes/prediction/DUEL_SAMPLE.md) gives a deterministic
  O(√(d log(ed))) comparison test at fixed error radius and distance d
  between centres, for arbitrary matroids. [Randomised trials](notes/prediction/DUEL_RACE.md)
  reduce this to O(√d) expected comparisons on every input.

* **[Rare comparisons and short lists](notes/prediction/RARE_SCALE.md).** A comparison
  can move many membership probabilities even when every adaptive
  experiment learns few bits per comparison. A linear list carrying
  constant probability mass suffices for progress on any matroid.

* **[Learning per comparison](notes/prediction/POSTERIOR.md).** It suffices to get any
  positive constant rate of squared change in membership probabilities
  under diffuse priors. A local threshold test gives a necessary
  condition on hard distributions at every scale.

* **[Union lower bound](notes/projections/UNION_BARRIER.md).** Even a single bit about
  all projections can force sorting on a nested matroid. Computing
  their union with a small worst-case error allowance is also hard.

* **[Batch prefix repair](notes/projections/BATCH_REPAIR.md).** A shared sampling filter
  handles even exponentially many projections. Combining the primal
  and reversed dual improves every prefix by up to t units in one
  batch. The cost depends on the union of projected answers.

* **[Simultaneous prefix repair](notes/repair/PREFIX_REPAIR.md).** One batch of
  nominations decreases every positive prefix deficit by at least one.
  Expected linear comparisons suffice for linear total prefix deficit.


* **[Nearly equal prefix ranks](notes/pivots/FLAT_PREFIX.md).** It suffices to solve
  [noisy partial prediction](notes/certificates/NOISY.md) on two bases when every weight
  prefix has rank within εn of half its size, for any fixed ε > 0.


* **[Constant-error prediction](notes/repair/PREDICT.md)** and **[suspended nominations](notes/certificates/NOMINATION.md)**
  each suffice for the general linear bound. The second allows a basis
  with many mistakes if enough rows have few cheaper replacements.
  [Fixed-round algorithms](notes/lower-bounds/BATCH_BARRIER.md) cannot even achieve the
  prediction target in linear comparisons on all binary matroids.


* **[Residual components](notes/exchanges/SWAP_COMPONENTS.md).** After any partial order,
  possible adjacent exchanges specify exactly which comparisons a fixed
  final round needs. Each component admits a matroid rank reproducing
  greedy on every compatible order. Lean proves the rank construction
  and both comparison implications. Computing the graph and new ranks
  can require exponential unweighted work. A target for [local
  drains](notes/heaps/DRAIN_GREEDY.md) is to expose many bounded-degree labels.

* **Reduction.** [Verification](THEORY.md) and filtering against a
  supplied candidate take expected linear comparisons by set maxima.
  Sampling, duality and the reduction to two disjoint bases isolate
  balanced instances. Discovering useful candidates cheaply remains
  the bottleneck.
* **Structure.** The [separation argument](notes/structure/MINORS.md) reduces a
  minor-closed class to its highly connected members. Written
  applications include bounded branch-width and, using the
  [deterministic MST preprint](https://arxiv.org/abs/2611.31187),
  regular matroids. Extending this route to every proper minor-closed
  binary subclass depends on [Grace–van Zwam 4.2](notes/structure/HYPOTHESIS.md).
  Even that would leave the class of all binary matroids.
* **Composition.** [Interchangeable slots](notes/structure/PORTS.md) permit graphic
  and quota nodes in the same tree. Linear local solvers cost
  O(n + sum of interface sizes). Lean covers rank and marginal
  lemmas. A long path can forward the same large set repeatedly.
* **What a summary must preserve.** [Continuation minors](notes/boundaries/CONTINUATIONS.md)
  specify the internal decisions required after a cut. For
  [spokes](notes/boundaries/SPOKES.md) connected-set maxima suffice and we can also
  pay for discovering the exterior decisions. A general method for
  controlling both costs is missing.
* **Lower bounds.** The proposed [binary bounds](notes/lower-bounds/BINARY.md) approach
  2n deterministic and 1.5n zero-error expected comparisons. They
  are written research arguments. Superlinear bounds concern
  [restricted local solvers](notes/lower-bounds/LOCAL.md), [premature ordering](notes/boundaries/BOUNDARY.md)
  or particular scan rules. The same local obstruction examples
  [admit a linear expected algorithm](notes/heaps/UPPER.md) once a global
  comparison partition is allowed.

## Named problems

No general resolution of the following is claimed. See the
[dated literature notes](OPEN_PROBLEMS.md) for further problems,
including median constants, sparse paving and unavoidable minors.

| Question | Progress here |
|---|---|
| [Gabow's prescribed exchanges](gabow/README.md) | Exhaustive binary computation through rank seven and all 2,784 unordered complementary pairs in Larson's rank-nine example. The bad first swap was already illustrated by Gabow in 1974. Lean covers abstract reachability certificates, not the enumeration. |
| [Deterministic set maxima](OPEN_PROBLEMS.md#set-maxima) | Equivalent to listing all best fundamental exchange partners, even for binary matroids. Finding one optimum basis need not reveal that list. |
| [Cyclic orderability](OPEN_PROBLEMS.md#cyclic) and [Rota](OPEN_PROBLEMS.md#rota) | Related structural questions. No general solution or linear comparison reduction here. |
| [Grace–van Zwam 4.2](notes/structure/HYPOTHESIS.md) | A precise conditional implication for optimisation and a proposed binary counterexample criterion. The known vertical-connectivity counterexample addresses a different hypothesis. |

## Next experiments, in priority order

1. **Strengthen the central proof.** Derive a 35n comparison tree by
   construction, or use an abstract query interface that makes
   uncharged weight access impossible. For online meld, refine the costed forest
   run into an executable array implementation.
2. **Formalise the two-heap recursion.** The [path and rounding
   lemmas](notes/heaps/TWO_HEAPS.md) now give a linear algorithm. Connect them
   to the full expression compiler and the recursive contraction.
3. **Keep the simplicity question distinct.** A short randomised
   algorithm or a simpler online first-report soft heap would still
   be useful. Test both staircase orientations and comparison reuse.
   The deterministic elementary solver already establishes linearity
   for laminar inputs.
