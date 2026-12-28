# Linear comparisons for matroid optimisation

Can every finite matroid be optimised using an expected linear number of
element comparisons on every input? **Open in these notes.** We have neither
a linear algorithm for arbitrary matroids nor a superlinear lower bound.
This is a research record, not a claim to have settled the literature.

[The exact filtering law](FILTER_LAW.md) gives the entire distribution
of Karger rejection counts from the rank-size table, even conditional
on sample rank and size. A uniform basis needs no recursive solve.

[Variation of simplification nullity](CLASS_VARIATION.md) counts
exactly the misses of the two-outsider test and gives a linear
solver when a hidden layout permits one independent crossing.

[Learning which groups compete](RIVAL_DRAIN.md) finds an order with
few disjoint improving exchanges across each boundary when one exists.
It allows separate unordered drains or exact local solvers.

[A random level](LEVEL_REPLAY.md) can force Ω(n log* n) comparisons
to learn an order for fresh tests with hindsight matchings.
[Count-based optimisation](SHUFFLE_COUNTS.md) solves every matroid
on that hierarchy in expected linear comparisons, even for arbitrary
sibling permutations.

[Sharing a seed across groups](BATCH_SEEDS.md) gives the sharp
tradeoff Θ(n + p² + np/t) for prediction with p clone groups and
at most t possible batches. The upper bound extends to hidden
classes of ordered exchanges.

[Random pairing versus fixed batches](CLONE_BATCH.md) gives sharp
one-round prediction bounds for p groups of interchangeable labels.
Random comparisons cost Θ(n + p²) in the worst case and a fixed
comparison graph costs Θ(np).

[Choosing rivals after sampling](TREE_REPLAY.md) gives a constant
number of adaptive tester runs for certain random tree distributions.
The matching can change with the sample. The general case remains open.

[Merging competing packets](PACKET_RIVALS.md) uses sampled
contractions to discover small groups, with an O(d³) approximation
to the best maximum connectivity of unions of groups of size at most d.

[Recursive rival discovery](RIVAL_RECURSION.md) allows fresh
linear-cost tester runs on ordinary inputs if repeated priorities
save a logarithmic factor raised to any fixed power greater than one.
Geometrically shrinking comparison batches suffice for the cost bound.

[Sampling adaptive trees](ADAPTIVE_TREES.md) lets a tester spend
comparisons to discover rivals. A predictor uses O(log(2 + log* n))
tester runs and O(n) further expected comparisons at fixed accuracy
and width. Finding a universally effective tester remains open.

[Routing through gap prices](TREE_SLOTS.md) characterises exactly
which comparisons a tree can cover. Testing its cuts independently
can lose a logarithmic factor even on a matching.

[Testing disagreements on trees](TREE_PACKING.md) gives a single
posterior coupling on arbitrary matroids that hides inversions from
every fixed tree, even with extra true comparisons chosen in hindsight.

[Shared representatives](SHARED_REPS.md) give exact expected
O(n log₂(2+kK)) comparisons for fractional exchange-edge covers
of width k and total weighted tree size Kn. This removes both the
log of log-star and the need for a per-label load bound.

[Hidden translations](RIVAL_SHIFTS.md) force large load for fixed trees.

[Competition under random contractions](RIVALS.md) recovers the
bins of a nested quota system and their order up to reversal.
Relative partner scores suffice even when absolute scores are small.

[Simultaneous packs](SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

[Recycling pair losers](HOLD_BIN.md) always produces a basis in at
most r comparisons. A connected example slips below half overlap.
Small circuits reveal useful groups even through a global quota.

[Random pair votes](PAIR_VOTE.md) measure the area under the
prefix-rank excess. Projection converts any weak vote into a
random feasible basis. Greedy completion can slip below half.

[Charging failed tests](TRACE_ERASURE.md) allows adaptive rows
under a hidden common deletion and measures overlap on the visits
actually made.

[A common hidden deletion](COMMON_ERASURE.md) can have linear size
when the proofs use target-specific chains and blocks of linear total
length. Different guesses of the deletion can be combined.

[Posterior peeling](POSTERIOR_PEEL.md) allows a common deletion of
unlikely winners before counting hidden exceptions. Two supplied
bases suffice even when the prediction can choose either polarity.

[Hidden deletions](HIDDEN_PEEL.md) let even losers count towards the
short-proof target. Each label may have its own unknown bounded set
of blockers. Repeated searches recover progress despite shared blockers.

[One-sided short proofs after any transcript](MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

[Conditional decisions without sorting](VIRTUAL_PACKETS.md) use
predecessor packets and an exact minimum-rank helper test.
[Repeated keys](PACKET_RATE.md) allow arbitrary multiplicity with
cost depending on rank per key or count error per key.

[Sorted set maxima](ORDERED_MAXIMA.md) cost expected O(m log₂(2+k))
comparisons on m keys for induced matching size k. This weakens the
crossing condition for delayed matroid solves.

[Delaying local solves](RANGE_BILL.md) charges the general comparison
rate at each merge to the winner-count range lost there. This gives
an expected bound for laminar repair sensitive to local problem sizes.

[Repair after branching quotas](LAMINAR_MERGE.md) costs deterministic
O(n log₂(2+k)) comparisons for relaxed nullity k. Overlapping
prerequisites incur an additional rank term inside the logarithm.

[Two orders after nested selection](NESTED_SCAN.md) give the exact
winner-count ranges along a scan. Bounded relaxed nullity suffices
for deterministic linear comparisons, and the local test can pass
even with linearly many wrong labels.

[Selection on uniform slices](UNIFORM_FLAGS.md) allows hidden
blocks of arbitrary rank. An unweighted search chooses the public
blocks, which may differ from the hidden ones.

[Hidden group sizes](FLAG_LOADS.md) replace a single density with
one number per rank. Bounded deviations from decreasing group
sizes suffice for exact expected linear comparisons.

[Covering losers](LOSER_COVER.md) gives exact expected linear
comparisons when all but a bounded number of labels belong to
reciprocal pairs. The algorithm need not know those pairs.

[Reciprocal prices](RECIPROCAL_PRICES.md) group losers using two
multiplicity vectors. Cheap prices on a hidden constant fraction
suffice for exact optimisation if the condition persists on minors.

[Hidden predecessor sets](PACKET_MENU.md) permit noisy unions of
packets. Repeated latest exchange partners give a concrete sufficient
condition even when the partner lies outside the local block.

[True-input windows](TRUE_WINDOW.md) weaken the sufficient preparation
target to a constant error fraction on the actual order. Many
incomparable predecessors can protect a single exchange.

[Marked frontiers](FRONT_EXACT.md) compute the exact worst independent
batch gain by a longest path, with a factor-four alternative that
stores only the prefix set.

[A prefix rank test](FRONT_CUT.md) only needs cut bits on competitors
available together. It gives a linear programme for bounding independent
batch gains and a four-chain example separating the tests.

[Predicting cut bits](CUT_DECODING.md) bounds the gain of every
independent batch by twice the mean count range of a random union
of colour classes of the possible-exchange graph.

[Sharing the boundary](SHARED_BOUNDARY.md) forces Ω(N log N)
comparisons on N labels for a single bit about conditional regional
answers, even when ordinary optimisation takes linear comparisons.

[A sharp range obstruction](VIRTUAL_SORTING.md) forces Ω(m log R)
comparisons for even one conditional bit in a region of m labels
with winner-count range R. The full instance has Θ(mR) labels.

[Conditional decisions](VIRTUAL_RANGE.md) use two virtual scans to
certify membership inside a region. Nested boundary constraints and
bounded internal components give deterministic linear comparisons
in the region size alone.

[Pretending the separator is sorted](VIRTUAL_SPLIT.md) gives
ordinary smaller problems with no new comparisons. Each discarded
label or hidden order exception costs at most one missed winner.

[Sorting a separator](SWAP_SHORE.md) splits the possible-exchange
graph without comparing across the cut. Summable separator costs
give deterministic linear comparisons. Hitting every triple that
can change an exchange partner leaves a matching.

[Deterministic prediction for repeated keys](GROUP_PORTAL.md)
uses O(m H log₂(2H) log₂(2HV/m)) comparisons for any fixed
fraction of errors on V occurrences of m keys, H = 1 + log* m.
The proof combines changing bases with packing splits.

[Recovering trigger order](PORTAL_FLOOD.md) improves the bound at
packing depth h to O(n H log₂²(2H)) for H = 1+h. Prediction is
deterministic. Exact optimisation uses randomised repair.

[Contracting a prediction after deleting exceptions](THIN_RESTRICTION.md)
preserves every rejection. Across rank fractions from 1/4 to 1/2,
a fixed gain over random overlap with this certificate would suffice
for linear comparisons.

[Disjoint routes](SPLIT_ROUTES.md) locate the missing winners in a
known network. A matching prediction costs at most the sum of local
rank deficiencies in missed winners.

[Four rows in binary matroids](XOR_FOUR.md) need additional searches
only where distinct prefix classes split simultaneously. Two ways
to price those searches give an instance-sensitive exact algorithm.

[Estimating win counts](COLOUR_COUNTS.md) makes three-row certificates
affordable without identifying their exact union. A positive density
of such certificates or other cheap decisions would suffice for linear
expected comparisons.

[Arrival scores](ARRIVAL_SCORES.md) give exact splits from a spanning
forest of any reference basis. One marked label suffices to encode
general optimisation if the least safe scores are required.

[Local scores](PARALLEL_SCORES.md) give many simultaneous tight cuts.
A parallel-pair inequality suffices and a matching charges mistakes
once across all score levels.

[Guess a comparison and split](PARALLEL_SPLIT.md) gives two ordinary
minors even when the guess is wrong. A local parallel-pair test
characterises all auxiliary matroids giving such splits.

[Direct-sum minor stability](SUMMAND_DISTANCE.md) shows that rank
error of range d costs at most 2d whole summands, sharply.
[Essential ideals](ESSENTIAL_IDEALS.md) give the largest set of
quota implications preserving all possible greedy answers.

[Sampling demand on hidden lists](LAYER_DEMAND.md) allows asymmetric
eligibility among winners inside tight layers. It applies to
overlapping quota sets even when the lists are unknown.

[Trimming sampled packets](TRIM_PACKET.md) removes the block size
bound when predecessor and successor sets within hidden blocks
have small primal and dual ranks respectively.
The false predictions are charged to a single contraction per side.

[Refreshing the screen](REFRESH_SCREEN.md) gives n L^(1/2+o(1))
expected comparisons under inverse logarithmic switch decay at
one scale. Only the original pointers need to survive into minors.

[Screening intervals](INTERVAL_SCREEN.md) handles hidden wide brackets
and gives o(n L) expected comparisons when normalised switch counts
vanish at the single scale 2^L, with L the general comparison factor.

[Short paths in improving exchanges](BANDWIDTH.md) give an exact
log-star rate in the hidden bandwidth of the improving graph.
The same note reduces two pointers to one with hidden exceptions.

[Unsorted packet thresholds](PACKET_THRESHOLD.md) test all extreme
rules against a sparse sample in expected linear comparisons and
give nearby pointers under inverse logarithmic switch decay.

[Counting expensive subsequences](SWING_BANDS.md) gives exact
expected linear comparisons when local switch densities decay as
an inverse power greater than one of the logarithm of block size.

[Random search budgets](SWING_BUDGET.md) let us pay the general
comparison rate only for hidden exceptions. Even a hidden positive
fraction with small local switches suffices for a recursive reduction.

[Insert only on failure](SWING_INSERT.md) gives exact expected linear
additional comparisons on any transcript with bounded simultaneous
switches. More generally the log-star rate can use the switch size.

[Sorted lists](CHAIN_TIERS.md) reduce the exact comparison rate from
log* n times logarithmic factors to the same function of the number
of lists. Even a hidden correct cover costs its description just once.

[Closing at a deadline](EXPIRY.md) gives a deterministic linear-comparison
split into ordinary minors sharing a slot per block, with at most εn
prediction errors for fixed ε. It uses the hidden exchange graph.

[Weighting ranks in hindsight](PRIORITY_RADIUS.md) forces bracket
shrinkage even counting just the endpoints of a matching selected
after the comparisons. The exceptional set can depend on the matching.

[Refining both endpoints](FOREST_RADIUS.md) puts a common slot in
every radius-r ball of a public graph in O(n r log₂(2r(1+log* n)))
comparisons at fixed accuracy, with geometric growth along walks.

[One forest for truthful lists](FOREST_LISTS.md) gives a sharp menu
bound for exchange matchings and deterministic preparation in
O(n log₂(2+log* n)) comparisons for fixed accuracy. Outside a small
exceptional set, every unresolved exchange has strictly nested brackets.

[Noisy binary matrices](MINOR_RECTANGLE.md) admit a selection and repair
bound on every minor. Large minors can still require the whole original
sparse description, even after allowing arbitrary auxiliary coordinates.

[A neighbourhood of poor references](REFERENCE_BALL.md) can hide an
arbitrary matroid. Moving a sublinear distance cannot give a linear
majority margin with a sparse remaining exchange graph.

[Two trees encode sparse binary matrices](TREE_EMBEDDING.md). With
arbitrary orders the tree problem is equivalent to charging linear
comparisons for a single XOR circuit of unrestricted depth.

[The third clock](THIRD_CLOCK.md) gives an additive majority margin
of exp(−d/2) per row of improving degree d. A binary tree construction
forces exponential loss for this margin in both orientations.

[Choosing a reference basis](CAPACITY_MENU.md) from exp(O(n/log n))
candidates costs expected linear comparisons. We pay for each outsider
with more than two improving exchanges at the best basis, plus εn.

[Deletion to a sparse graph class](SPARSE_DELETION.md) gives
a+b+√(ab)+εn expected deletions when a rows and b columns suffice.
It allows different components to use different solvers.

[Leave two improving exchanges per outsider](STAR_DELETION.md).
A linear-comparison search finds a reduction to two spanning forests
with expected deletion cost at most 3a+b+εn when removing a rows
and b outsiders would suffice.

[Testing a survivor proposal](SAMPLED_PARTNERS.md) uses a constant
number of unweighted sample bases. One list of masks works for all
proposed sets and orders with small empirical errors.

[Arbitrarily many partners](MANY_PARTNERS.md). Contraction lets us
match almost all disagreements between stable filters even after
deleting any linear number of edges. No rank deficit assumption is needed.

[Four exchange partners](FOUR_PARTNERS.md). When two price orders
have stable random-half filters with small rank deficit, their
disagreements admit four nearly complete inversion matchings with
no edge reuse.

[Forecasting whole bucket addresses](REVERSE_FORECAST.md) removes
the logarithmic penalty on each interval's random-half deficit.
A backwards count gives a deterministic sorting bound and an
expected comparison bound for stopping at unordered buckets.

[A fresh half of the survivors](FILTER_RESIDUAL.md) is almost a
basis when sampling stalls. A certificate algorithm just on balanced
instances with small random rank deficit would lower the paid threshold
below 3/4.

[Extra contraction rank](SHIELD_MARGIN.md) measures exactly the
majority margin for series pairs and the longest known chain for
graphic pair requests.

[Adaptive contraction](ADAPTIVE_SHIELD.md) closes the common price gap
with O(u log(2+h)) comparisons on the u unmarked keys for at most h
marked wins. [Series pairs](SHIELD_REDUCTION.md) encode arbitrary basis
optimisation in this task even when all unmarked labels always win.

[How much can a prefix count move?](RELEASE_RANGE.md)
Two releases attain the entire range. A hierarchy with widely spaced
levels gives linear expected comparisons under any fixed power tail
on these ranges, with no need to learn them first.

[Fewest low-depth pieces](SEAM_REPAIR.md).
Find the minimum number t of cuts in expected linear comparisons
at fixed depth. Residual area R bounds missed winners by √(t R),
even if most original gaps exceed the depth budget.

[Merging through a few bad gaps](GAP_MERGE.md).
Linear expected comparisons if at most n^(1−ε) layout gaps exceed
a fixed deficit, with no bound on the peak. With linear area the
exception allowance improves to n/(1+log* n)^ε.

[All prefix bases at bounded deficit](DEPTH_SCAN.md).
Every fixed maximum layout deficit gives linear expected comparisons.
The same simulator handles adaptive maximum queries whose replies
draw arcs of bounded overlap.

[One outstanding loss per gap](RETIRE_CUT.md).
Recognise layouts with maximum deficit one and compute every prefix
basis on them in expected linear comparisons, with one final audit.

[Distance travelled in a public layout](LAYOUT_SLACK.md).
Bounded average rank deficit across the gaps gives expected
O(n (1 + J(n))) comparisons, where J iterates log-star itself.
The layout can predict every membership bit incorrectly.

[Sharing prices across contractions](ATOM_SLICES.md).
Many disjoint slices of a surrogate can share a single sampling
and error budget, even when cuts split visible blocks.

[What a sample can see](ATOM_WINDOWS.md).
Disjoint windows bound prediction error. Even approximate ranks
and free comparisons touching the sample face a round lower bound.

[When exact hidden prices are expensive](ATOM_BARRIER.md).
Exchange witnesses force disjoint contributions on random binary
matroids, simultaneously over all bases and small-block partitions.
One uniform surrogate escapes the obstruction.

[Sample the constraints too](ATOM_PILOT.md).
For capacitated paths, charge the square root of vertex throughput.
The same proof handles distinct matroid constraints on shared resources.

[Two drops can still need almost every copy](SLOPE_GAP.md).
Weighted selection separates short codes from small auxiliary
matroids. [Aligned transfers](TWO_DROPS.md) suffice for two copies.

[Count the drops, forget the prices](DROP_CODE.md).
A joint greedy answer needs one bounded counter per key outside
a known chain. Prediction can tolerate arbitrarily many copies
when the number of marginal drops stays small.

[Distinguish counts without fitting their values](COUNT_COVER.md).
A nested test characterises exactly what one auxiliary greedy answer
determines. The heavy-key family has a linear-size helper.

[One heavy key forces quadratic signed cost](HEAVY_KEY.md).
Even a constant-error fit with capped coefficients can be expensive
on a fixed grouping. Selection solves the examples in linear comparisons.

[Compress repeated keys using signed ranks](SIGNED_SKETCH.md).
A fractional fit of greedy counts can pay for a small recursive
solver. A dual test asks for correlation with one ordinary matroid.

[Pay less when projections keep choosing the same winners](UNION_CHARGE.md).
With total rank at most n, a sublinear union lets us recover the
whole table with linear overhead and sublinear recursive input.

[Pay for overlapping projections by total rank](ROW_SKETCH.md).
Sample whole matroids to forecast counts and repair on symmetric copies.
This lets many references share the cost of finding certified winners.

[Prepaying a few demands to merge pilot choices](CONTEXT_HEIGHT.md).
Bound the cost by overlap along a single path, with an exact limit
for independent binary choices.

[One report survives every allowed deletion](DELETION_SPAN.md).
Two spans serve many pilots with separate exceptions. A random
restriction in the proof bounds the cost of protecting all choices.

[Pay for a common set of demands once](SHARED_PILOT.md).
A short list of approximate pilots tolerates unknown omissions while
keeping local costs small across every block.

[Choosing a different sample in every block](LOCAL_ANCHOR.md).
Batch overlapping blocks and colours in two spans, then optimise
globally over unions of affordable pieces.

[One sample gives every extension of a cover](ROW_ANCHOR.md).
Two comparison spans let us optimise over every superset of a sample,
even with quadratically many fragmented slots.

[Dropping rows can unlock a whole subtree](SLOT_MERGE.md).
Let the cover algorithm decide which rows to drop to merge slots.

[Learning shared suspects without forecasting them](HYBRID_CHARGES.md).
Use a single scan for public slots and choose local trees adaptively.

[Choosing the tree after the comparisons](ADAPTIVE_CHARGES.md).
Compete with every retained subset and hierarchy, paying for forecast
errors only at the dearest retained row of each public type.

[A tree of charges for arbitrary suspect lists](TREE_CHARGES.md).
Different row scans share one allowance per eligible subtree.
[Grouped pivot descent](GROUPED_PIVOT.md) handles all the copies
in expected linear comparisons, even with quadratically many slots.

[Only later centres can force a payment](SLIDING_SWEEP.md).
Nested rank squares let us ignore some cheaper exchange partners
without losing distinctness of the remaining charges.

[Spending the singleton savings only once](SHARED_SWEEP.md).
A common modified order allows overlapping groups of predictions
to share one error allowance under a stronger partner test.

[A further error needs a fresh suspect](STAR_SWEEP.md).
A cutoff argument handles arbitrarily many singleton errors under
an ordering condition. Three batched searches suffice for the public test.

[Three errors need at least three suspects](TWO_SUSPECTS.md).
The matching conjecture holds for every Hall test with at most two
neighbours, including the case of two singleton rows and their union.

[One outsider cannot be the sole suspect twice](SELF_WITNESS.md).
Two minimum searches identify whole groups with at most one mistake.
A directed cycle is necessary for the general matching to fail.

[Keeping the witnesses together](MARKED_WITNESS.md) uses a shared
random sample and short lists. The first witness must be compatible
with the second, and each outsider pays at most once.

[Restricting the rank square](WITNESS_WINDOW.md) shrinks both
witness lists at the same comparison cost. One late column can
separate a zero score guarantee from a linear one.

[Choosing which predictions to keep](WITNESS_CUT.md) combines two
witness tests with a bipartite cover. On a binary family the joint
bound saves a linear number of rows where either test alone saves none.

[One matching covers every mistaken label](EXCHANGE_SATURATION.md)
using reversed possible exchanges. Two maxima per outsider bound the
mistakes on a specified subset of the predicted basis.

[Three chains](EXCHANGE_GRID.md) show why common winners matter.
With d missed winners only about 2√d disjoint possible exchanges
may join the two sets of disagreements. This is sharp for the
three-chain construction.

[Disjoint possible exchanges](EXCHANGE_COVER.md) pay for each missed
winner. This lets a rank-slack prediction leave some pairs unresolved,
even when those pairs form a dense graph.

[Perfect pairings after comparisons](IDEAL_MATCHING.md) avoid all known
comparisons over real or complex representations if either shore may
supply both ends. A related prediction bound holds for all matroids.

[One distribution on pairs](UNIVERSAL_PAIRS.md) matches, for example, 99% of two
disjoint bases while charging every rank slack O(√log n). It also removes
the inverse-separation logarithm from the fractional prediction bound.

[One worst order](TIGHT_LIFT.md) measures the exact worst error after
grouping and splits repair into two disjoint low-rank calls and a final minor.

[Stopped mask prices](STOPPED_PRICES.md) give a sharp square-root
logarithmic cost per unit of average slack at constant pair separation.

[Making groups interchangeable](GROUP_PRICES.md) has an exact error
formula and costs at most two wrong bits per hidden price exception.

[Unordered prices](UNORDERED_PRICES.md) remove the cost of ordering
hidden cutoffs and allow arbitrary overlapping sets.

[Comparing price regions](PRICE_REGIONS.md) reduces the dependence on
the number of quota runs from linear to square root.

[A shared quota forecast](QUOTA_FORECAST.md) needs one comparison per
contraction after sampling and allows crossing constraints.

[Random contractions](RANDOM_SLOTS.md) reduce the general question to
predicting one bit per label with a small constant error rate.
[Identifying uncertain bits](CONTRACTION_COST.md) can cost a logarithmic
factor even on a uniform matroid.

[One test per outsider](SLOT_TRANSFER.md) transfers local prefix
bounds across a sorted subset, allowing several long chains and
arbitrary cross comparisons.

[Long sorted chains](SWING_CUT.md) of arbitrary lengths and number
admit exact expected linear comparisons at bounded switch size,
including a version with exceptional comparisons.

[Layered prefix repair](SWING_LAYERS.md) gives an exact linear
comparison bound on a single transcript of bounded height and
bounded simultaneous switches.

[Local costs of simultaneous switches](SWING_COST.md) need only be
small on a positive fraction, with no global width assumption.

[Moving an antichain between two slots](SWING.md) gives a sufficient
condition for linear comparisons. The order of all labels without
short proofs has a linear description when few can switch together.

[Arbitrary comparison transcripts](IDEAL_LIFT.md) admit an exact
minimax fit to any auxiliary matroid with just two extra selections.

[Fitting a path to a basis](PORT_FIT.md) gives an exact minimax formula
for any matroid and ordered buckets. With the optimum supplied the
layout lower bound is tight for every error scale in the worst case.

[Approximate layouts can require sorting](PORT_SORTING.md) even when
the true basis is fixed. This rules out a single high-accuracy one-bit
tree prediction after sublinear preliminary fixings on arbitrary matroids.

[Routing exchanges through tree edges](PORT_CLOSURE.md) characterises
exactly when a linear-comparison tree relaxation preserves the optimum.

[Hidden block prices](PRICE_BLOCKS.md) give linear comparisons under a
separation condition at the actual optimum, allowing hidden exceptions.
A tree layout with bounded price count gives O(n log(2 + log* n)).

[A hidden layout](HIDDEN_LAYOUT.md) requires linear information even
on a graphic example. A small menu fails with exponentially high
probability under one distribution of prices.

[Paired width after comparisons](IDEAL_PAIRS.md) has an exact formula
on compatible orders, an obstruction to fixed layouts and a subadditive
bound for matroid unions.

[Localising the defect](IDEAL_CUTS.md) only charges pairs of ideals
whose differences lie on opposite shores of one tree cut. The global
defect may be linear, even in a single possible-exchange component.

[Solving between context changes](IDEAL_BLOCKS.md) gives deterministic
linear comparisons for arbitrary matroids given bounded ideal defect
and a comparison order of bounded cut width as defined there.

[Two possible prefixes](IDEAL_POLAR.md) give a sharp bound for
randomised prefix prediction. Constant pairwise rank defect can still
force logarithmic expected deficit, even in one graphic component.

[Small errors on possible prefixes](IDEAL_GAP.md) suffice for exact
repair. Lean constructs a single basis with uniformly bounded deficits
from any approximate nonnegative integer count on comparison ideals.

[Independent corrections](GAP_COMPONENTS.md) separate any rank relaxation
into components. Only one needs solving, determined by the unordered
relaxed optimum. Lean checks the rank construction and greedy identity.

[Restore one family](SLOT_PIVOT.md) solves priced slots for arbitrarily
many mutually crossing nested chains in deterministic linear total time.

[Two crossing families](SLOT_PAIR.md) combine two priced-slot solvers
with linear extra work. In particular two mutually crossing nested
chains admit deterministic linear total time including assignment.

[Short paths can lose a logarithm](LONG_DETOURS.md). With two true
optima on a binary matroid, imposing any fixed path length loses
Ω(k log k) extra pairs after k exceptions, even for a matching
against disjoint paths.

[One basis change restores missing exchanges](PIVOT_CUBE.md).
Worst greedy disagreement bounds the loss in any ordered paired minor
additively. The changed labels route all restored pairs in the original
fundamental graph with explicit restrictions on their positions.

[Peeling outer windows](SLOT_LAYERS.md) gives deterministic linear
total work for priced unit slots at bounded strict containment depth,
including a full assignment. Short windows can nest more deeply.

[Unions with large, overlapping operands](UNION_ROUTES.md) admit
expected linear comparisons for arbitrary mixtures of paving, dual
paving and bounded-size matroids with linear total incidence. The
same holds for rank errors O(s/log₂²(2+s)) from uniform on s labels.

[Linear comparisons through sparse submodular tables](ROUTE_TIMES.md)
gives exact expected linear comparisons for O(n) bounded-arity,
bounded-width tables with unrestricted variable degrees. This includes
unions of arbitrary bounded-size matroids with O(n) total incidences.

[Delaying packs and replaying exchanges](DELAY_PACKS.md) gives
deterministic O(n log₂(k+2)) comparisons when each layout edge
separates at most k pairs of any ordered paired minor. This includes
bounded split width and allows unbounded ordinary connectivity.

[Charging only improving exchanges](PACK_THRESHOLDS.md) gives an
expected bound sensitive to the actual price order. It can be linear
even when every layout has paired width proportional to n.

[Certifying winners from a nearby exchange graph](INTERFACE_CORNERS.md)
gives deterministic linear comparisons for arbitrary matroids within
bounded rank error of a bounded-interface submodular table tree.
The two optimal bases may be disjoint.

[Local free product errors](FREE_MERGE.md) add across ordered splits.
Sublinear power bounds on balanced splits give expected linear
comparisons, including for typical random triangular binary matrices
on every weight order.

[Binary staircase approximation](LINE_STAIRCASE.md) requires
rank error of order at least √n. At this scale even triangular
matrices with every transversal a basis capture arbitrary binary
matroid optimisation.

[A fixed staircase captures the general comparison problem](STAIRCASE_RATE.md).
Additive rank error d reduces exact optimisation to the comparison
rate on d labels, independently of tree height. Even a slowly growing
allowance can encode arbitrary instances with essentially no loss in
the comparison rate.

[Rank approximation by shallow quota trees](RANK_COLOURS.md)
controls worst-order greedy error on arbitrary matroids. Two
constructive rank tests per layer suffice to witness a large error.
A second proof allows overlapping prerequisites and dependent masks.

[Hindsight interval projections can fail](INTERVAL_BARRIER.md)
even on highly connected binary matroids where one fallible partition
prediction suffices. Whole-block orders give an exact error formula.

[Compress overlapping projections](PROJECTION_SPLIT.md) to one
solve. Linear average coverage on uniform orders by a fixed list
of linear total rank gives a worst-order partial prediction. A
hindsight version uses sparse independent assignments in slices.

[Local tests for a minimal counterexample](CRITICAL_CUT.md) force
expansion on every cheaper scale. A coarse selection algorithm can
exploit disjoint cheap lifts and dense restrictions even in intervals
chosen with hindsight.

[Comparison costs of connected witnesses](CORE_PRODUCT.md) add
across cores. Failure of a uniform linear bound forces connected
examples with exponentially many equally sized minimal obstructions.
Their individual costs account for the whole optimum up to O(n).

[Keeping a prescribed direct sum connected](CONNECTORS.md) costs at
most 2t−2 extra labels for t connected pieces. The bound is sharp
even for binary matroids. This gives a finite connected exclusion
test for the direct-sum reduction.

[Three unavoidable families](LAMINAR_OBSTRUCTIONS.md) characterise
bounded binary packing height. Excluding one fan, one laminar matroid
and the dual of one laminar matroid suffices for exact expected linear
comparisons. The class may contain every nested staircase.

[Linear comparisons from excluding a fan and a staircase](BINARY_PACKING.md).
A tree of connected direct-sum minors forces a long induced path
or a large half-graph. Together with packing depth this gives exact
expected linear comparisons under the two exclusions. For binary
matroids excluding a fan suffices.

[Shifting the matching](SHIFTED_PAIRS.md) gives linear loss after
deletions in the disjoint-pair case on classes excluding one fan
and one staircase. It also bounds the height of ordered connected
partitions of a fundamental graph.

[Common prices on connected groups](STABLE_CONTACTS.md) give
deterministic linear preparation on classes excluding one fan and
one staircase. Outside a small exceptional set every unresolved
exchange must nest. Lean checks the finite colouring theorem.

[Fans and staircases](HALF_GRAPH.md) characterise the minor-closed
classes with bounded directed distance on matched exchanges. This
puts a constant bound on the size of a witness to incompatible
prices in these classes.

[Reading cap changes backwards](CAP_WINDOWS.md) bypasses the
finite-plane example. On every matroid a large remaining matching
of nonnested contacts must support ordered branching trees with
strictly decreasing upper bounds.

[Reusing earlier upper bounds](RECORD_CAPS.md) charges dense
graphs by triangular patterns around each target. A finite-plane
example forces many such charges for this decoder.

[Saving a rejected rank](WIRE_FORECAST.md) extends chronological
forecasts to reachability networks of arbitrary depth. Every cut
wire pays once across all targets. Linear-size bounded-depth
networks give linear comparison preparation.

[Two marks per timed path](MULTI_RESERVE.md) gives a sharp half
guarantee for disjoint marks. Keeping every path instead gives
independent layers with a geometric tail. Fully disjoint timed
paths can still carry rank at least the number of live tests.

[Reserve one vertex of each path](TIMED_PATHS.md) respects the
individual scan windows and gives independent representatives.
The resulting rank bound ignores conflicts between strong components.
A binary example rules out full disjointness within the windows.

[Credit the other side of a Hall obstruction](SCAN_CREDIT.md)
gives the minimum extra rank for a fixed scan. Six exceptions can
force linear rank in the earlier blocker lists while the revised
cost is zero. Large remaining costs require disjoint paths.

[Testing incompatible pairs in one scan](CONFLICT_SCAN.md)
allows cycles. A shared set of blocking labels costs its marginal
rank once. Sampling columns handles bounded competition even
when each competing column is arbitrarily large.

[Rematching with partial orders](DOT_REACH.md) changes the orders
for each Hall test. After k exceptions an acyclic graph of routes
between columns of height h gives at most (1+h)k lost pairs.
This also works with the unresolved edges of a transcript.

[Order windows for crossing dots](DOT_WINDOW.md) bound matching
loss by counting possible departures and arrivals separately in
each column. Two exceptions can create quadratically many new
reversed exchanges while the bound certifies zero crossing dots.

[Where new exchanges can appear](TWO_HOP.md) locates both
endpoints within two directed steps of a small set in the old
graphs. This gives linear matching loss for bounded full degrees
and bounded surviving component size on one side.

[Inserting matched labels into the scan](INTERLEAVE.md) saves
linear rank over placing them at the ends. Two spanning tests give
the exact minimum charge. At zero cost only local disagreements
can lie on an obstructing cycle alongside exterior labels.

[Matching outside a smaller problem](EXTERIOR.md) bounds the
remaining disagreement by placing matched labels on either side
of a scan. It removes the dense attachments at zero rank cost.

[Eight exceptions can force linearly many false pairs](SLOT_BARRIER.md).
Even cheap recursive rank splits and a choice of either direction
cannot rescue exact avoidance. The example has a perfect matching.

[Two positions per label](TWO_SLOTS.md) gives a matching bound
when the two orders agree on one shore. Choosing an order separately
for each obstruction helps, but a strongly connected binary example
defeats even that test.

[Count the other candidates too](WINDOW_SAMPLE.md) gives a linear
matching loss in the rank charges of arbitrary split leaves. Dense
cross-column exchanges can cost one even with unbounded cover size.

[Reorder a surplus test](SURPLUS_ORDER.md) bounds matching loss
by a feedback vertex set of three exchange graphs with precedence
constraints. Binary examples separate the bounds and exhibit cycles.

[Vary the candidates](SURPLUS_TEST.md) bypasses an unbounded
contraction cost. In auxiliary rank one at most four further pairs
are lost if all Y precede the mark, regardless of dependency depth.

[Match the prefix and keep its surplus](PREFIX_PIVOT.md) bypasses
long prerequisite chains at a rank cost for switching contractions.
In auxiliary rank one this gives loss at most four beyond the initial
reduction when the prefix switch preserves columns.

[Move the prerequisites of a mark first](PARALLEL_SPAN.md) charges
the minimum basis weight of the auxiliary matroid for dependency
depths. A long chain can cost nothing once its rank is covered.

[Pay for a mark or restart there](BATCH_SPAN.md) bounds matching
loss by a choice at each marked position. A loopless rank-one
auxiliary matroid now costs at most four additional pairs even
with arbitrarily many runs.

[Reordering across marks](MARK_SPAN.md) uses a rank-at-most-k
matroid to decide which labels can move earlier. It can recover
almost every pair when restarting gives zero, but a rank-one
example defeats the new rule in both directions.

[Rematching between greedy disagreements](RESTART.md) handles
arbitrary alternation when the average prefix imbalance at the
marked positions is bounded. A single mark can require changing
arbitrarily many partners.

[Testing entire rows in disjoint windows](ROW_WINDOW.md) gives
linear matching loss for a bounded number of passes, with arbitrary
row sizes and a separate penalty for misplaced labels.

[Recomputing the optima](REFIT.md) after deleting k labels leaves
at most 4k reversed-exchange components crossing the old partitions
across both graphs combined. This gives linear matching loss when
the recomputed components have bounded size.

[A single hole defeats cheap splitting](DENSE_SPLIT.md) gives a rational
example where every cheap tree retains a large leaf with different
minors. Dense exchanges give a separate matching rule for such leaves.

[Splitting at a rank cost](RANK_SPLIT.md) extends the strong component
argument to recursive cuts. A complete bipartite set of backward
exchanges can cost one unit, independent of its vertex cover.

[Strong components after deletion](SEED_COMPONENTS.md) share a rank
budget of k after k exceptions. Matching loss is linear for bounded
component size and for simple directed cycles of arbitrary length.

[Joint seeds](JOINT_SEEDS.md) give an exact test for the worst
disagreement of two greedy answers after any comparison transcript.
Lean verifies the hitting set and parallel closure characterisations.

[Making the last competitor lose](LATE_SUPPORT.md) bounds every masked
test on arbitrary exchange graphs. When one reversed graph is a
matching, bounded average late competition gives linear matching loss.

[Restoring deleted labels](RESTORE_TEST.md) lets us set matched pairs
aside without a common basis. For two surviving matchings, any large
loss requires many paths through bad pairs alone.

[Changing the common basis](MIXED_TESTS.md) reduces a logarithmic
test-cover lower bound to three tests on a binary family. A general
pivot criterion gives linear matching loss under a path condition.

[Testing two minors at the same basis](TRIANGULAR_TEST.md) gives linear
matching loss in the pair case at bounded average backwards degree.
Two such tests handle a binary family needing arbitrarily many
adjacent-swap orders. Lean verifies the rank bound.

[Adjacent swaps](ADJACENT_BUDGET.md) give O(k) matching loss at
bounded precedence height in the disjoint-pair case. A binary family
with two genuine optima needs arbitrarily many common orders but
only one adjacent-swap test order.

[Broken dots form decreasing subsequences](DOT_LAYERS.md).
Removing Z can disconnect at most λ(Z) pairs from any increasing
sequence of canonical dots across both graphs combined. Lean checks
the rank and connectivity argument.

[A binary interval construction](INTERVAL_FACTOR.md) shows the
logarithm is necessary if one basis is only checked on the paired
edges. It leaves the case of two true optima open.

[Charging broken pairs to ranks](PAIR_BUDGET.md) bounds the loss
after k deletions by O(k log(1+k)) for arbitrary orders when one
surviving reversed graph has maximum degree one. The bound is
independent of the promotion height.

[Promoting batches](BATCH_CELLS.md) gives a robust matching for
two arbitrary orders with loss at most 3kL after k deletions.
L is a dependency height bounded by the number of winner runs on
the disagreement set. Lean checks the coin argument.

[Robust disagreement matching](ROBUST_CELLS.md) tolerates k deleted
vertices at a cost of at most 3k pairs when one order puts its basis
first. A shared random cut also handles arbitrary low-connectivity
partitions. Lean checks the sampling argument.

[One matching inside two exchange partitions](DOT_CELLS.md) works
for **every matroid**. Each disagreement pair is connected by reversed
exchanges at both bases. The paths can differ. Lean proves this from
the rank axioms.

[Learning overlapping hidden partitions](ADAPTIVE_BALLS.md) gives
expected **linear comparisons** for sparse transversal presentations,
sparse directed linkage networks and [sparse unions of bounded-size
strongly base-orderable matroids](ADAPTIVE_BALLS.md#unions-with-strongly-base-orderable-operands),
even with exponential growth.
The proof uses symmetric exchanges and free structural computation.

[Choosing a proxy after comparisons](SIX_PROXIES.md) costs exactly
one comparison per Vámos block for zero error. The same choice
works with six hidden inputs inside a larger submodular minimum.

[Routing through submodular tables](LOCAL_TRANSPORT.md) extends the
sparse network bound to hidden variables and arbitrary local matroids.
Bounded-size union operands with O(n) incidences suffice, and slow
incidence growth gives linear comparisons.

[Padding repeated unions](UNION_OBSTRUCTION.md) cannot produce Vámos
even by minors when every multiplicity is at least three. Arbitrarily
high multiplicities give exactly the minors of transversal matroids.

[Scaling matroid unions](UNION_PILOT.md) gives expected O(n + P r/√d)
comparisons for the union of d copies of **any** matroid, with union
rank r, H = 1 + log* n and P = O(H log₂³(2H)). The bound also handles
mixtures, charging each winner according to its assigned type.

[Sampling whole blocks](BLOCK_PILOT.md) permits private competition
and an arbitrary shared submodular cost. It gives linear comparisons
with bounded blocks and O(n/(H³ log₂⁸(2H))) shared bits, H = 1 + log* n.
The repeated-key solver also handles polynomially many copies in H
at the same comparison rate per key as for a single occurrence.

[Scaling capacities on random samples](SCALED_PILOT.md) gives exact
optimisation in expected O(n + P Σ √f) comparisons for directed
networks, summing optimal path loads f on finite arcs only. Here
P = H log₂³(2H), H = 1 + log* n, up to constant factors. This gives
linear comparisons for n/P² job types with arbitrary eligibility.

[Greedy error under submodular minimisation](PROJECTED_VARIATION.md)
never increases when replacing a local table. This gives several
bits per cut with unrelated groupings on different edges, and an
exact comparison bound for unions of overlapping matroids.

[One bit across each cut](SPLIT_WIDTH.md) charges the smaller of
the connectivity before and after a prefix, maximised over prefixes.
The charges add on a tree and give expected linear comparisons for
bounded width even when ordinary connectivity is unbounded.

[Changing resolution](RESOLUTION.md) charges interactions by rank
loss at each scale. It gives expected linear comparisons under a
summability condition on arbitrary matroid partitions, or on job
window lengths, and a related bound for matrix approximations.

[Safe releases](SAFE_RELEASE.md) preserve every prefix span after
deleting marked labels in a contraction. At prefix width two every
maximal safe release returns all obtainable winners. Independent
marks give doubly exponential decay of the live rank in this subproblem.

[Combining pair projections](RELEASE_FOLD.md) makes the two-thirds
step repeatable. Each surviving winner needs at most a third as
many released rows at hidden prefix width two. One projection
can still realise the whole pair union at width three, and can
fail at four even on two binary bases.

[Small row releases](RELEASE_WITNESS.md) certify two thirds of
the winners in one expected linear batch at hidden prefix width
two. An adaptive sampling inequality controls the release sizes
for arbitrary matroids.

[Joint error prices](JOINT_PRICE.md) give an exact local test on
arbitrary comparison orders. On two binary bases, even fractional
contractions can miss a linear prediction gain on every subset.

[A rank bound on late rejections](RANK_TAIL.md) makes the paired
reduction robust. Additive rank error e leaves at most 2h+84e
undecided labels after six small-error repairs.

[A symmetric rank table on pairs](PAIR_KERNEL.md) lets two selections
settle three quarters of the labels. The remaining quarter can carry
an arbitrary balanced matroid. Even on ordinary lifted pairs, choosing
the sample after comparisons can beat every fixed sampling law.

[Correlated filters](FILTER_COUPLING.md) separate the paid sample
from the rank analysis by coupling a different extension to each
label. Sampling pairs together gives a linear net gain on a family
where the ordinary independent filter loses at every rate.

[Single insertions](MASK_BOUNDARY.md) certify additional losers
whenever two independent filters disagree on many labels. At the
paid endpoint one solved sample predicts every fresh sample with
sublinear expected error.

[Shared padding](SHARED_PADDING.md) transfers any prediction advantage
from two bases to arbitrary matroids with arbitrarily small loss, even
if almost every half is a basis. Together with [thinned repair](THINNED_SQUARE.md),
a penalty of 64/5 per error suffices for partial guesses.

[Two sampling policies](TILT_PAIR.md) convert any fixed prediction
advantage on two-base matroids into a quadratic improvement in
certified progress. Repeated replay preserves bit decisions.

[Replaying experiments](MASK_REPLAY.md) removes the restriction on
seeing the sample. At the sampling endpoint it yields fixed two-base
instances resisting every linear-cost membership predictor with
positive constant advantage.

[Paying for exact calls](PAID_DENSITY.md) lowers the critical rank
fraction bound to 3/4 plus any fixed positive constant. At the
endpoint a random dual restriction has nearly fair winner marginals.

[Critical density](CRITICAL_DENSITY.md) gives a uniformly dense
hard sequence if linear optimisation fails. Even an auxiliary problem
whose winners almost all lift cannot gain a linear rank excess.

[Noisy majorities](NOISY_CORE.md) allow mistakes in a recursive
auxiliary problem. For restrictions the best expected score is
a distance to a transformed basis polytope at balanced rank.

[Nearly minimum covers](PIVOT_DESCENT.md) cost expected linear
comparisons for fixed accuracy. A reference basis whose improving
exchanges have maximum matching size bounded away from full rank
by a constant fraction now suffices for a majority step.

[Auxiliary matroids](IDEAL_CORE.md) can guarantee a majority even
when no contraction works in either direction. For ordered buckets
the best margin equals the minimum overlap of two possible optima.

[Majority in a contraction](MAJORITY_CORE.md) gives a sufficient
condition for expected linear comparisons. In the smaller orientation
find a list covering the projected winners with more winners than
surplus candidates by a linear margin.

[Sharing a cover across a tree](SWITCH_COVER.md) charges repeated
violations once per constant-sign run. A single ordinary cover
suffices for an arbitrary sequence of feasible unordered swaps
retired immediately after each batch.

[Stable pivot batches](STABLE_PIVOTS.md) are exactly the ideals of
a dependency order. Two projections test them without pairing up
the endpoints. A two-step update also packs local and remaining
error intervals together into the old profile.

[Sparse binary layers](PROJECTION_LAYERS.md) limit the union of
small projections even when the release limit grows linearly
with n for each fixed degree parameter. The obstruction holds
in both polarities at a fixed reference.

**[Repair with repeated keys](KEY_SEAL.md)** now costs expected
O(n + k H log₂³(2H)) comparisons for n keys, total count error k
and H = 1 + log* n, even with unbounded multiplicities. [Changing the reference basis](KEY_FLOOD.md)
improves the sufficient batch-gain target to O(n/(H log₂²(2H)))
with no rectangle hypothesis.

[Independent mistakes](PACKET_DISAGREEMENT.md) can all be switched
in one batch. Covering comparisons with rectangles and colouring
the remaining labels gives bounds both with and without packets.

[Releasing a basis in stages](REBASE.md) preserves free winners.
Freezing both sides can nearly double the number of mistakes even
on a graph, despite improving the weight.

[Unordered sample blocks](BLOCK_CONFLICTS.md) replace the sorting
factor log n by log(2+p) for deterministic menu prediction, where p
measures triangular exchange patterns between candidates. Local
matroid ranks account for unresolved comparisons.

[Sorted sample conflicts](CHAIN_CONFLICTS.md) give deterministic
linear-comparison prediction to any fixed error fraction from
a list of exp(O(n/log n)) bases. Each disagreement on the sample
forces a distinct incompatible slot outside it.

[Adaptive selection](BATCH_UPDATES.md) updates each surviving batch
by one rectangle of arcs. Sorting a sublinear set of anchors alone
leaves linear batch gain on connected simple cubic graphs.

[Before seeing the answers](BATCH_INTERVALS.md), a fixed comparison
graph must hit certain interval overlap graphs to prevent large
batch gains. A linear nonadaptive budget fails even for the median,
and a binary family forces unboundedly many adaptive rounds.

[The batch graph](BATCH_GRAPH.md) tests whether one independent
batch can take basis A to basis B. The Fano matroid separates
maximum batch gain from VC dimension, although sublinearity of
either implies sublinearity of both.

[Unsorted anchors](UNSORTED_ANCHORS.md) reduce the sufficient
preparation target to expected O(n/log log n) new winners in any
one independent batch. Round each element to its latest sampled
predecessor and solve on repeated keys. The same bound on VC dimension
suffices. This improves the [sorted sample](WITNESS_ANCHORS.md) criterion.

[Independent batches](BATCH_DISTANCE.md) characterise the diameter
of compatible orders within a factor of two. With sparse anchors this
improves the comparison-height factor to O(log²(2n)) for O(n) extra
comparisons. A logarithmic obstruction remains for this technique.

[Random cut prices](CUT_PRICES.md) improve the K² promotion bound
to K√m for m cuts, or O(K^(3/2) √log(2+K)) for any number of cuts.

[Fractional cuts](RANGE_CUBE.md) predict the basis without taking
intersections. A cover of possible exchange pairs of range cost K
allows at most K² new winners when promoting one comparison level.

[Crossing cuts](RANGE_UNION.md) of range one can have union and
intersection of range half the comparison height, even on a cycle
with parallel edges. A height-dependent upper bound matches in order.

[Winner count ranges](CHAIN_RANGE.md) give a deterministic merge
bound. Once the unsettled labels in a region are comparable, their
number equals the range of possible winner counts in the region.

[Independent cuts at each merge](DELAYED_BOUNDARY.md) turn a partial
order into a rank bound on the labels still undecided. The two sides
can use different cuts and forget the order of all fixed labels.

[Hidden cubes with true quotas](RANK_CUBE.md) preserve the obstruction
even when given actual node ranks, a relaxed optimum and a public
partition into two bases. The relaxed answer can have sublinear nullity.

[Hidden hypercubes](HIDDEN_CUBE.md) defeat even arbitrary random
interleavings chosen from a laminar prerequisite tree alone. This
restriction matters because the matroid itself can guide our choices.

[Random depth-first orders](DEPTH_FIRST.md) estimate worst prediction
error on series-parallel orders within O(√h) at parallel depth h.
A hypercube example makes this sharp for every subtree orientation.

[Random whole-block orders](BLOCK_ORDER.md) expose at least 1/e of
the worst prediction error over all interleavings, including for
disjoint chains of nested requests with unbounded source degree.

[A random rank query](RECEIPT_CUT.md) estimates the maximum joint
promotions within a sharp factor four for disjoint groups, with a
degree-dependent extension to overlapping sources.

[Choosing trees](TREE_PEEL.md) gives an exact compatibility test for
exchange requests across weight orders and a joint rank bound on how
many losers can win despite incomplete evidence.

[Local closure times](LOCAL_TIMES.md) let a tree detect rejections
in an arbitrary matroid using nearly full sets. Earlier losers and
previously certified predecessors may contribute to the span.

[Trees with extra rank](RANK_SLACK.md) give expected O(n log(2+k))
comparisons if each circuit fits in a tree node of rank at most k
above its own. The underlying comparison test uses distinct closure
times and can cover individual exchanges across several trees.

[Interval releases](RANGE_RELEASE.md) handle arbitrary interval jobs
in expected O(n (1+log* n)) comparisons. [Uncrossing](UNCROSS.md)
characterises one-sided noncrossing exchange matchings.

[Unions of prefixes](PREFIX_UNIONS.md) give expected O(n log(2d))
comparisons when each node may impose arbitrary quotas combining
prefixes of d child lists, provided these describe a matroid.
This includes choosing minimum-cost slots for interval jobs when
a bounded number of slots meets every job window.

[Crossing prefix covers](CROSSING_PREFIX.md) need only pay for
prefixes ending at rejections. A hidden quotient can absorb
shared rank deficits. A single fixed forest can fail on n/10
prefixes in expectation.

[Hidden spanning sets](TREE_SPANS.md) give a local test for arbitrary
matroids and expected linear comparisons for bounded fractional load
of local circuit covers. Different trees may contribute different
parts of the same witness.

[Overlapping quota trees](TREE_PRICES.md) give expected linear
comparisons whenever a fixed number of laminar systems together
describe matroid independence. Two trees already allow connected
examples needing exponentially many terms in a minimum of laminar
rank functions.

[Preserving selected circuits](CIRCUIT_FOREST.md) reduces to
a component test. Minimal obstructions have unbounded length even
at rank three. [Tree schedules](QUOTA_FOREST.md) give the full
laminar approximation identity.

[Scheduling delayed jobs](QUOTA_SCHEDULE.md) exactly measures the
best total rank error of a nested relaxation. Deleting rows until
no delays help gives a prediction criterion for arbitrary priors.

[Gap-sensitive median repair](GAP_HEIGHT.md) allows bounded rank
errors on every cyclic flat except a bounded number per chain.
A single algorithm adapts to the threshold.

[Crossing quotas with prefix witnesses](SPARSE_QUOTAS.md) give a
deterministic linear bound when the total smaller-side size is
linear. Rows can share a reference set. This combines overlapping
minor answers and lets the analysis choose witnesses in hindsight.

[One extra quota](ONE_CAP.md) on the incoming basis after each
old contraction already encodes every matroid. With sixfold padding
even rank tests involving up to a third of either basis look uniform
in both orientations. The reduction also gives an exact converse
using one core optimum and two selections.

[Two forests with arbitrary predecessors](PREDECESSOR_FOREST.md)
give expected linear comparisons when each label is spanned by
known cheaper labels and at most two reference rows. The cheaper
labels may themselves be outsiders. Redundant rows give a list
of bounded size containing the full optimum.

[Two choices per nomination round](SECOND_CHOICE.md) reduce the
hard-prior loss from 36 per cheaper exchange to 71 per pair, with
an initial factor two. A [self-dual tree example](PROJECTION_TREE.md)
forces exponential loss for any fixed projection size in the
common suspension approach over the rationals.

[Reverse prices](REVERSE_PRICES.md) combine weight separation
and induced exchange stars. On a hypothetical hard prior, removing
whole reverse runs and recomputing neighbourhoods must pack a
linear fraction of the labels with high probability, for every
fixed star size.

[Releasing a small core](CORE_REPAIR.md) improves repeated-key
count repair to O(n + k H log₂²(2H) (1 + log₂ b)) expected
comparisons, where k is the total absolute count error,
H = 1 + log* n and b = ⌈log₂(2 + log₂(n+1))⌉. New outside winners
are charged once along a path of samples.

[Replacement orders](PILOT_ORDERS.md) only need to preserve pilot
answers and the bracket tests on their exchange partners. This
can reduce the shared information from superlinear to linear
on the same input distribution.

[Pairwise separation](ARROW_CUT.md) gives expected O(h(n+J))
comparisons when a hidden cut separates every uncompared pair with
probability at least 1/h on each order. J measures the information
shared by the two suborders given the cut. The cut can depend on the
order. The proof uses prediction with actual exchange partners and
one information budget for the entire repair tree.

**[Recover hidden blocks from earlier probes](FLOOD.md).** On
arbitrary matroids the expected comparison bound is now
O(n H log₂²(2H)), H = 1 + log* n. Each successful probe helps
decode the next pass. Only exceptions need extra edges in the
message. This is a written proof with partial Lean verification.

[One-pass decoding](ERASE_FLOOD.md) saves a factor log₂(2H)
under a bound on dependence between anchor replies. The decoder
can reconstruct the very replies where its forecasts failed.
Whether this helps on every input remains open.

**[Nominate or describe a smaller forest](DENSE_SEAL.md).** For
H = 1 + log* n the general expected comparison bound improves to
O(n H² log₂(2 + log₂ H) / log₂(2H)). The written proof uses
nominations when many vertices have low internal degree and a
compressed description of connected dominating sets otherwise.
Lean verification is partial.

**[General iterated-logarithm bound](SEAL.md).** A written proof
gives O(n (1 + log* n)²) expected comparisons on every order. Closing
components as outsiders arrive leaves logarithmic-size prediction
problems. A forest degree code hides which labels went together.
[Binary tree shapes](PRICE_CHAIN.md#2-the-rank-bill-is-linear-even-for-adaptive-retention)
make prediction deterministic. The exact repair still uses randomness.
The same construction transfers expected linear bounds through
excluded direct sums without a line-length assumption. Lean
verification is partial.

**[Elementary general comparison bound](SPLIT_CODE.md).** One exchange
forest describes all levels of a binary search. A deterministic search
over possible transcripts gives O(n log log n) expected comparisons
for every matroid and input order, with randomness only in sampling
anchors. The enumeration can be exponential.
[Lean proves correctness and the expected comparison bound together](LinearMatroid/SplitCorrect.lean)
for the executable `splitDirect`, with independent anchor sampling.
Run `lake env lean SplitDemo.lean` for small binary examples.

**[Excluding repeated circuits](CIRCUIT_PRICES.md).** For any fixed
k and t, excluding t copies of a (k+1)-element circuit in direct
sum as a minor gives expected linear comparisons. We allow a range
of prices and handle exceptional exchanges by nomination. The
argument also gives a sufficient condition on a positive fraction
of the exchange neighbourhoods on general matroids.

**[Excluding independent parallel pairs](PRICE_CHAIN.md).** For every
fixed t, excluding the direct sum of t parallel pairs as a minor
suffices for expected linear comparisons. More generally a menu of
exp(O(n)) dual price vectors suffices for constant-error prediction.
The algorithm builds a sorted chain and pays only for rank guesses
on the labels it retains. The proof is partly formalised in Lean.

**[One forest for many matroids](JOINT_FOREST.md).** Any fixed
batch on the same n labels costs O(n log log n + h) expected
comparisons when h bits describe the joint output. This includes
arbitrary submodular greedy increments. Up to log n matroids fit
the same asymptotic budget as one.

**[Repairing counts](COUNT_REPAIR.md).** Predict the number of wins
per key across a batch, even with repeated occurrences. Errors can
cancel across rows. Repair costs the linear term once plus a double
times a triple logarithm per unit of net error.

**[A matching lower bound for reporting all splits](CUT_BARRIER.md).**
Even adaptive interval cuts down to size n^α for fixed 0 < α < 1
can force Ω(n log log n) comparisons on nested and outerplanar graphic
matroids. The optimum can be public and n/24 labels can be removed
individually for free.

**[Earlier general expected comparison bound](CHANNEL_RAMPS.md).** For every
matroid and input order the written argument gives an exact answer in
O(n log₂(2L)) expected comparisons, L = 1 + log₂ n. It uses
[noisy prefix observations](CHANNEL_SPLIT.md) and [adaptive stopping paths](STOPPED_PATHS.md).
Formal verification is partial. This and the [earlier square-root bound](BATCH_VARIANCE.md)
allow expensive structural searches and give no efficient total time guarantee.

* **[Exchange forests and singleton coverage](CONTACT_FOREST.md)** —
  sample each label with constant probability. No pair needs to
  survive together, and each projection can have a different grouping.
  A minimum spanning forest of the exchange graph costs 4n bits.
* **[Hidden projections of adaptive transcripts](MASKED_TRANSCRIPT.md)**
  — recover only the requested answers seen by a mask, with earlier
  answers available. This permits copy layouts on random subsets.
* **[Monotone copy layouts](MONOTONE_SLOTS.md)** — linear expected
  comparisons for arbitrarily many copies of a shuffle with varying
  multiplicities and monotone occurrence rows. A short index prefix
  can settle many comparisons at once.
* **[Packet spans](PACKET_SPAN.md)** — the interleaving cost can
  depend on average overlap alone. The proof bounds the closest
  external exchange per packet even with unrestricted layouts.
* **[Interleaved packets](INTERLEAVED_PACKETS.md)** — hidden packets
  can overlap. If at most w others start during each packet, the
  baseline is O(n log(2+w)), with a joint internal deficit charge.
* **[Hidden shuffled packets](HIDDEN_PACKETS.md)** — the two-level
  grouping can be hidden. The cost pays mutual information about the
  grouping plus the packet and internal entropy deficits. Terminal
  components need only local packet order.
* **[Shuffled packets and submodular greedy](PACKET_GREEDY.md)** —
  linear expected comparisons for every matroid under independent
  uniform sibling shuffles in any known tree. The general submodular
  bound pays output entropy and input entropy deficit.
* **[Adaptive threshold requests](ADAPTIVE_SOURCES.md)** — repeat
  the certificate tests on the same frozen batch, requesting the
  source of each small-group threshold. This extends bounded sharing
  to hidden mixtures and projections using only one-key event bounds
  on boxes.
* **[Robustness to a change of law](READ_DIVERGENCE.md)** — a single
  solver for each reference Q costs O(n + KL(P ‖ Q)) in expectation
  under any order law P, for fixed sharing bound.
* **[Bounded sharing alone](READ_LIMIT.md)** — every matroid admits
  linear expected comparisons if each independent random input
  feeds at most a fixed number of keys. A key may read arbitrarily
  many inputs, even with singular pair distributions.
* **[Shared random inputs](READ_KEYS.md)** — linear expected
  comparisons on every matroid for bounded reuse of independent
  randomness and bounded pair densities. [Correlated rare moves](RARE_TREE.md)
  force the full double logarithm for the stopped-path client and
  escape the product projection bound.
* **[Load variation](LOAD_VARIATION.md)** — cut load is half the
  total variation of prefix connectivity. [Global pivot cells](PIVOT_LOAD.md)
  can force Ω(n log n) aggregate load in every hierarchy even when
  local rank pivots solve the instance in linear expected comparisons.
* **[Binary padding](BINARY_PADDING.md)** — exact optimisation on
  binary matroids reduces to instances with linear girth, linear
  cogirth and expanding cuts. Even there quantile cells can leave
  almost all labels incident to improving exchanges.
* **[Cut loads](CUT_LOAD.md)** — pay for winners across each cut
  in a supplied hierarchy. Linear expected comparisons suffice for
  power-sublinear loads on a balanced tree, even with dense improving
  graphs. [Batch correction](BATCH_CORRECTION.md) repairs many
  predictions together at cost governed by their actual errors.
* **[Exchange boundaries](EXCHANGE_BOUNDARY.md)** —
  expected O(n log₂(2+w)) comparisons when improving exchanges at
  one reference basis form a graph of treewidth w. Two extremal
  releases certify decisions through all larger releases.
* **[Spanning active cells](CELL_SPAN.md)** —
  find a subset of all true comparisons preserving any known integral
  monotone submodular value r in expected O(n log₂(2+r/n)) comparisons.
* **[One prediction on the original matroid](REPAIR_FRONTIER.md)** —
  k wrong membership bits cost O(n + k b log₂(2b)) expected
  comparisons to repair, with b = 1 + log₂(1 + log₂ n).
  Includes bounds for low rank, small pivot deficit, hierarchical
  partitions and perturbed binary representations.
* **[Correct guessed edges with set extrema](BUCKET_GRAPH.md)** —
  with W mistakes on n keys, two-sided bucket tests recover every
  direction in expected O(n log₂(2+W/n)) comparisons.
* **[Laminar quotas on repeated keys](LABEL_LAMINAR.md)** —
  arbitrary height and multiplicity in expected O(n log₂(2+r/n))
  comparisons for n labels and rank r. Two opposite samples leave
  only rounding losses. The [submodular span bound](SPAN_BATCH.md)
  transfers a length bound to rank for any restriction-closed class.
* **[Individual occurrence filtering](OCCURRENCE_FILTER.md)** —
  for arbitrary matroids with n distinct weight labels and rank r,
  keep at most 2r occurrences in expectation given a half-sample
  optimum. This gives O(n + r (1 + log₂ log₂(2+r))²) expected
  comparisons independent of the occurrence count.
* **[Many matroids on shared keys](BATCH_BASES.md)** —
  all sorted answers in expected O(n log₂(2+Σ rᵢ²/n)) comparisons.
  Given one optimum this also solves n nearby minor histories of
  length b in expected O(n log₂(2+b)) comparisons.
* **[Sampled subsets can miss a graph of pairs](SPARSE_PROJECTIONS.md)** —
  the sampling condition below can exempt any O(n) pairs, even at
  unbounded degree, provided each label still has constant coverage.
* **[Entropy deficit on sampled subsets](PROJECTED_PRIORS.md)** —
  linear expected comparisons if every pair is sampled with constant
  probability conditional on the input and the sampled order has
  O(n) expected divergence from a product order model.
* **[Information shared by two suborders](SUBORDER_CUT.md)** —
  for any order prior, exact optimisation in O(n + J) expected
  comparisons. J is the mean mutual information between the two
  relative orders after a random red-blue colouring.
* **[Overlapping dependencies on a graph](GRAPH_ANCHORS.md)** —
  exact linear expected comparisons when each key is independent
  of the vector outside its known bounded neighbourhood.
* **[Independent blocks with arbitrary internal dependence](BLOCK_ANCHORS.md)** —
  exact optimisation in linear expected comparisons for bounded
  block size. This includes two lists sharing one random permutation.
* **[Hidden mixtures of independent weights](ANCHOR_INFORMATION.md)** —
  exact optimisation in O(n + log h + D) expected comparisons for
  any order prior at KL divergence D from a mixture of h product
  models. Also tolerates O(n/log n) adversarial moves.
* **[Exact optimisation for independent nonidentical weights](PRODUCT_EXACT.md)** —
  deterministic, correct on every order, with linear expected
  comparisons for any known product law on the weights.
* **[Predict almost the entire basis in one batch](PRODUCT_GRID.md)** —
  independent nonidentical priorities with adversarial moves.
* **[Deterministic MST without an approximate queue at runtime](MST_TABLES.md)** —
  synthesise local searches by backward induction, then finish the
  residual graph with two exact Prim passes.
* **[Checking only the local MST](MST_ROOT.md)** — discard the frontier
  and growth tree. One traversal from the last vertex finds the exceptions.
* **[Deterministic MST by pairing full arrays](MST_FLUSH.md)** —
  replace the soft heap in graph exploration and check the boundary
  once at the end. Includes a linear RAM time argument.
* **[Independent block samples](DONOR.md)** — repair a product
  sample to a basis with the original winner marginals. The bound
  is independent of block size.
* **[Switching whole blocks between bases](MASK_SWITCH.md)** —
  independently shuffle each block across a table of bases and
  repair the rows with a logarithmic cost in the table height.
* **[Learning splits from threshold partners](PARTNER_CODE.md)** —
  a maximum spanning forest pays for finding the hidden intervals.
* **[Caching comparisons through a recursion](PIVOTAL_TREE.md)** —
  linear total cost for every fixed-radius neighbourhood of frequent
  threshold partners in every ordered slice.
* **[Frequent threshold partners](PIVOTAL_GRAPH.md)** — when independent
  rounding loses linear rank, many disjoint pairs are often pivotal.
  Cutting these pairs spends a bounded budget across recursive splits.
* **[Repeated greedy tests](PROBE_STABILITY.md)** — a comparison budget
  from changes to random greedy bases and a test of candidate hard priors.
* **[Menus of candidate bases](MENU_FILTER.md)** — learn the first
  disagreements, with a bound in terms of affine dimension.
* **[Advancing packets](PACKET_SHIFT.md)** — a deterministic bound
  from one partition into groups with the prefix property.
* **[Growing interfaces](TABLE_PROBES.md)** — deterministic O(n log(k+2))
  comparisons for tree tables with k bits per edge.
* **[A fixed number of heaps](TABLE_RANK.md)** — a tree of submodular
  rank tables gives deterministic linear comparisons with a bounded
  number of auxiliary bits per edge.
* **[Two heaps with transfers](TWO_HEAPS.md)** — deterministic linear
  comparisons through arbitrary alternations of direct sums, truncations
  and dual truncations above disjoint leaf solvers. Includes a
  [Python implementation](two_heaps.py).
* **[Multiscale repair](SCALE_REPAIR.md)** — use finer partitions of the
  original matroid to predict answers deeper in the recursion.
* **[A uniform reference basis prices a split](FACE_BUDGET.md)** —
  one rank defect controls every release and pays for recursion via
  the number of surviving bases.
* **[Adaptive set extrema](GUARDED_CUBES.md)** — even exposing
  short actual certificates on a positive fraction of labels needs
  unbounded rounds at linear query cost on binary matroids.
* **[Local chains and shared deletion](LOCAL_BLOCKERS.md)** — sort
  selected internal markers while handling arbitrary leaf endpoints.
* **[A multiscale obstruction](TREE_ESCAPE.md)** — two binary bases
  where even n^c extra comparisons for fixed c < 1 leave a linear
  number of targets without fractional blockers.
* **[Binning proof endpoints](CONE_BINS.md)** — leave the targets
  unclassified and bypass a bounded-radius grouping obstruction.
* **[Random deletion of upsets](CONE_DELETION.md)** — recover a
  positive fraction of short wins with no hypothesis on loss proofs
  when most downsets meet boundedly many chains.
* **[Fractional countertests](FRACTIONAL_CLAIMS.md)** — positive
  coverage of short wins suffices if losses block them fractionally.
* **[Two-row projection unions](ROW_SPLIT.md)** — an equivalent
  table problem and a lower bound for fixed witness lists.
* **[A separation on the same binary matroids](SPARSE_NOISE.md)** —
  expected linear optimisation on every input and a sorting lower
  bound for grouped projection reports even on random inputs.
* **[Choosing and grouping laminar projections](MENU_BARRIER.md)**
  — even sublinear advice and large groups can require superlinear
  comparisons for partial optimisation.
* **[A sorting lower bound for fixed laminar projections](BRANCH_BARRIER.md)**
  — binary examples requiring Ω(n log n) comparisons to determine the
  individual projected answers, even with comparison sharing.
* **[Largest safe nested quotas](CIRCUIT_QUOTA.md)** — an exact circuit
  test and shortest path algorithm for arbitrary ordered batches.
* **[Lifting paired minors](PAIR_TOWER.md)** — two nested quota problems
  certify winners and losers in the original matroid.
* **[Parallel pairs or a nested staircase](PAIR_STAIR.md)** — two
  unavoidable minors in a long paired sequence and a deterministic
  linear bound for classes excluding both patterns.
* **[Packing ordered minors by repeating a flat](FLAT_PACKING.md)** —
  a rank proof extending the direct-sum result to all minor-closed
  classes excluding a fixed long line or its dual.
* **[Excluding direct sums in binary matroids](BINARY_SPACERS.md)** — how
  two intervening blocks remove a dimension of interaction, extending
  the regular-matroid comparison bound to repeated Fano obstructions.
* **[Constant-error prediction suffices](PREDICT.md)** — a reduction for
  arbitrary matroids, with [single-prediction repair](REPAIR.md) and a
  [lower bound for fixed comparison rounds](BATCH_BARRIER.md).


* **[Research status and next questions](STATUS.md)** — results, proof
  boundaries and progress on the named conjectures.
* **[Linear-Time Selection under Laminar Quotas](paper/laminar.pdf)**
  — a self-contained paper with the algorithm, examples and proof.
  [LaTeX sources and proof guide](paper/) · [Extended draft](paper/selection.pdf) · [Publication plan](paper/PLAN.md).
* **[Executable elementary solver in Lean](DIRECT.md)** — the recursive
  [Python algorithm](two_sided.py) ported to Lean with correctness and
  a 35n comparison bound for basis selection. The [metered version](RAM.md)
  proves **linear total charged work** for operation trees and quota
  trees, including empty operations. Try [LinearDemo.lean](LinearDemo.lean).
  Flat rules and compatible DAG inputs have separate polynomial bounds.
* **[Random pivoting](PIVOTS.md)** — tight worst-case expected bound
  Θ(n min(h, log n)) for depth h, with a balanced binary counterexample.
* **[Dual melds and Higgs lifts](MELD.md)** — an open heap represents
  a quotient pair. Two finite obstructions separate the quota class
  from closure under ordinary truncations.
* **[Beyond quota trees](QUOTIENTS.md)** — substituting matroid blocks,
  what a pair of endpoint bases forgets across a cut, and a two-heap
  problem for truncation and dual truncation.
* **[Unordered substitution](PORTS.md)** — combining graphic and quota
  algorithms through interchangeable slots, with a Lean rank proof.
* **[Live elements across cuts](BOUNDARY.md)** — a comparison bound
  for all matroids, two-basis residuals over finite fields, and a sorting
  obstruction even for graphic matroids.
* **[Which comparisons still matter?](paper/components.pdf)** — exact
  fixed-round comparisons and a decomposition into independent matroid
  problems after a partial order. [Proof guide and Lean links](SWAP_COMPONENTS.md).
* **[Deferred comparisons](DEFERRED.md)** — how the width of a partial
  order determines the exact number of internal comparisons needed
  after a two-star summary.
* **[Continuation queries](CONTINUATIONS.md)** — which contractions
  an outside block can request, connected-set maxima in a graph, and
  the limits of sorted-row selection.
* **[Spoke summaries](SPOKES.md)** — graph Cartesian trees, paying for
  the exterior and a tight preprocessing tradeoff on spiders.
* **[DAG quotas](DAG.md)** — compatible splits still admit 35n queries.
  A single shared leaf can otherwise defeat every comparison-only solver.
* **[Splits and shared heap views](SPLITS.md)** — rank-one splits force
  sorting complexity. Shared deletion has an equivalent matching
  formulation and can break greedy optimality even without empty pops.
* **[Comparison model](FORMAL.md#comparison-model)** — a Boolean oracle on
  pairs of labels, a proved query count, and optimality for every weak
  order. The same trees maximise signed integer sums among bases.
* **[Soft heaps for the double-ended problem](SOFT_TWO.md)** — an alternative
  Lean proof using first reports from static soft min-heaps on unsorted
  batches, with a [Python implementation](soft_two.py).
* **[Lower and upper quotas](TWO_SIDED.md)** — Lean proves 35n
  comparisons for [flat lists of laminar intervals](LinearMatroid/TwoFlatRun.lean)
  and 70n for the [three final sets of a shy double-ended meldable
  heap](LinearMatroid/TwoExecute.lean). See the [proof guide](FORMAL.md#two-sided-quotas-and-double-ended-heaps),
  [path lemma](TWOPATH.md) and [Python prototype](two_sided.py).
* **[Laminar matroids in Lean](FORMAL.md#from-a-family-of-sets-to-a-basis)** — a deterministic
  bound of 65,536n weight comparisons from a list of nested or disjoint
  quotas, with [exchange](LinearMatroid/Exchange.lean) and the selection
  and shy-heap special cases.
* **[Lean theorems and proof guide](FORMAL.md)** — linear comparison
  trees for raw heap evaluation, destructive melds and hierarchical
  quotas. Includes separate sorted-block and order-statistic proofs.
* **[Sparse samples for arbitrary two-ended trees](DESCENT.md)** —
  an O(n^(1/3)) terminal sample certifies at least a quarter of the labels.
  [Lean comparison proof](LinearMatroid/Descent.lean).
* **[Online Sync Heap with destructive meld](MELD_SYNC.md)** — O(n + d log(1+k))
  across multiple queues. Lean checks the [costed runs](LinearMatroid/MeldQueues.lean)
  and a [matching worst-case family](LinearMatroid/MeldTight.lean) on one queue.
* **[Online Sync Heap without soft heaps](SYNC.md)** — binomial rank
  sweep, online analysis, [implementation](shy/sync_heap.py) and tests.
* **[Elementary shy-heap evaluation](shy/README.md)** — a written linear-time
  argument without soft heaps, a Python implementation and reference
  checks. The Lean theorems bound weight comparisons.
* [Hierarchical quotas](LAMINAR.md) — deterministic linear comparisons
  for laminar matroids via complementary packet certificates.
* [Sparse local ranks](shy/SPARSE.md) — compression that provably leaves
  some local deletion identities undecided.
* [Arbitrary packets](shy/PACKETS.md) — deterministic compression with
  two-sided rank certificates, plus [bin sampling](shy/BINS.md) and
  [partial Quicksort alternatives](shy/PARTITION.md).
* [Gabow experiments](gabow/README.md) — exhaustive binary verification
  through rank 7 and all complementary pairs in Larson’s rank-9 example.
* [Open problems in the literature](OPEN_PROBLEMS.md) — comparison bounds,
  prescribed exchanges, cyclic orderings, basis packing and excluded minors.
* [Open problem — Grace–van Zwam Hypothesis 4.2](HYPOTHESIS.md).
  Prove or refute the structure conjecture, starting with the binary case.
* [Minor-closed classes](MINORS.md) — reduction to k-connected members,
  deterministic linear comparisons for regular matroids and bounded
  branch-width, and a conditional extension to proper binary subclasses.
* [Problem, reductions and bounds](THEORY.md) — verification, sampling,
  two complementary bases, easy classes, and a lower bound per component.
* [Superlinear bounds for local solvers](LOCAL.md) — even arbitrary
  deductions from unordered local optima require Ω(n^{3/2}) participation
  on the original matroids and Ω(n log n) with certified minor operations.
  These are also comparison bounds for self-contained calls.
* [Binary comparison lower bounds](BINARY.md) — proposed direct decision-tree
  bounds of (2−o(1))n deterministic and (3/2−o(1))n Las Vegas comparisons.
  These are written arguments, outside the Lean development.
* [Positive results](UPPER.md) — a global pivot solves the binary examples.
  One-sided certification plus sampling gives expected linear comparisons
  for laminar matroids and trees of truncated direct sums of easy blocks.
* [Heap evaluation and soft heaps](HEAPS.md) — Matthias Görgens's example,
  his observable interface, and what a simpler implementation would need.
* [Local certificates and their limits](COVERS.md) — a weighted overlap
  bound and a binary family where even adaptive tests on half-size
  restrictions certify only a vanishing fraction at linear participation.
  Even on evolving certified minors, constant-fraction progress this way
  requires Ω(n log n) participation.
* [Existing Lean work](PRIOR.md) — where to find the separate heap solver,
  matroid proofs and cost models in the sibling checkout.
* [Lean declarations and trust boundary](#lean) below.

The most useful distinction is between **finding** a certificate and
**using** one. We know how to filter against any fixed candidate basis in
expected linear comparisons. We can also combine many local filters safely.
The missing step for unrestricted matroids is finding enough informative
filters at small total cost.

## Lean

This repository uses Lean 4.37.1 and its standard library only. From here run

```sh
lake build
lake env lean Audit.lean
lake env lean -s 65536 DirectDemo.lean
lake env lean Demo.lean
```

The second command prints the axioms of the main results. No local checkout
of Mathlib or of the sibling project is required.

[DirectDemo.lean](DirectDemo.lean) runs the [recursive implementation](DIRECT.md)
on heaps and laminar quotas, including a 4,376-label example.
[Demo.lean](Demo.lean) runs three earlier examples. The proofs refer directly to
the executable definitions.

* [FamilyRun.correct](LinearMatroid/FamilyRun.lean) covers the compiler
  for nested or disjoint upper quotas. The example compiles four labels
  with at most one of the first two and at most two overall, then reuses
  the tree for three different comparison oracles. Compilation enumerates
  weak orders and candidate masks. Use small examples.

* [TwoRun.correct](LinearMatroid/TwoRun.lean) covers arbitrary operation
  trees with distinct labels. Build the two completion programs once
  without weights, then run them with any weights. For the five-label
  example, weights `[9,1,7,3,8]` give minima `[1,3]`, survivors `[2,4]`
  and maxima `[0]` in 14 comparisons. All equal weights take 12.
  The 15,552n bound applies to queries on the supplied weights.
  [Synthesis](LinearMatroid/Synthesize.lean) enumerates weak orders and
  searches for comparison trees, so keep examples small. The recursive
  solver proves search succeeds. The resulting trees may ask different
  questions from that solver.
* [SoftOrder.certificates](LinearMatroid/SoftRun.lean) implements the
  [soft-heap](SOFT_TWO.md) grouping and scan directly. On a legal drain
  that reports 7 together with 0, the representatives are 0 and 3.
  Rejecting representative 0 marks only 0. The bound of 3n comparisons
  covers grouping and scanning. The drain and the sample answer are
  supplied separately. This example does not execute the full recursive
  soft-heap solver.

| File | Main results in namespace `LinearMatroid` |
| --- | --- |
| [Decision.lean](LinearMatroid/Decision.lean) | `Decision.offline`, `Decision.meld`, `Decision.laminar` |
| [PacketSolve.lean](LinearMatroid/PacketSolve.lean) | `LaminarPackets.tree_bound`, `Decision.packet_laminar` |
| [Epochs.lean](LinearMatroid/Epochs.lean) | `Decision.observations`, `Decision.comparison_calls` |
| [Shy.lean](LinearMatroid/Shy.lean) | `Shy.from_empty`, `Shy.scaled_scan`, `Shy.gap_lift` |
| [ShySize.lean](LinearMatroid/ShySize.lean) | `Shy.lift_count`, `Shy.pass_bound`, `Shy.total_size` |
| [Cover.lean](LinearMatroid/Cover.lean) | `Rank.smaller`, `restrict_take`, `greedy_rank`, `cover_safe`, `cover_bound` |
| [Reduction.lean](LinearMatroid/Reduction.lean) | `two_covers`, `total_size`, `resident_excess`, `credit_step` |
| [Gabow.lean](LinearMatroid/Gabow.lean) | `Gabow.cut_iff`, `Gabow.checkCut_iff`, `Gabow.graded_search_iff` |
| [Separation.lean](LinearMatroid/Separation.lean) | `split_loss`, `small_side`, `pass_cost`, `pass_quarter`, `both_passes`, `quotient_take` |
| [SignProbe.lean](LinearMatroid/SignProbe.lean) | `Probe.mean_reads`, `reveal_growth`, `iter_growth` |
| [Barrier.lean](LinearMatroid/Barrier.lean) | `rejection_bound`, `barrier`, `productive_step`, `progress_bound` |

`Rank` takes the empty rank, unit increments and diminishing returns as
hypotheses. On a finite ground these hold for the ordinary matroid rank.
Masks are predicates. Read the input list as a permutation from heaviest
to lightest, so the suffix at an occurrence consists of its cheaper rivals.
`takeItem` is the rank-increment characterisation of greedy membership.
The list is a specification device. Giving it to a real algorithm would
give away the sorted order. Interpret counts as set sizes on duplicate-free
lists. Repeated entries in a list of **tests** are allowed.

The [progress lemmas](LinearMatroid/Progress.lean) also check the local
inequalities in the one-sided reduction. The complete algorithmic and
expectation arguments are written proofs in [UPPER.md](UPPER.md).

The general-matroid reduction lemmas prove certificate implications and
counting arguments. They leave test construction, generic greedy
optimality and duality outside their scope. The [heap proofs](FORMAL.md)
separately establish decision-tree bounds for the stated classes.
`two_covers` takes coverage by the two greedy scans as a hypothesis.
`resident_excess` assumes inclusion of hard deletions in reports.
`barrier` assumes rank bounds, whose probabilistic existence proof is in
[COVERS.md](COVERS.md). These are ordinary theorem parameters, not postulates.
No claim about Lean wall time follows from an abstract count.
