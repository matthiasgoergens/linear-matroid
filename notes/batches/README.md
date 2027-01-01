# Batched optimisation and set extrema

[All topics](../README.md) · [Alphabetical index](../INDEX.md)

* [`ACTIVE_SPAN`](ACTIVE_SPAN.md) — A basis of all true comparisons
* [`ADAPTIVE_CHARGES`](ADAPTIVE_CHARGES.md) — Choosing the row tree after the comparisons
* [`ADAPTIVE_CUT`](ADAPTIVE_CUT.md) — A hidden cut through the actual dependencies
* [`ADAPTIVE_PRODUCT`](ADAPTIVE_PRODUCT.md) — Adaptive submodular requests on independent nonidentical keys
* [`ADAPTIVE_SHUFFLE`](ADAPTIVE_SHUFFLE.md) — A lazy comparison tree for adaptive matroid requests
* [`BACKWARD_PROBE`](BACKWARD_PROBE.md) — A later obstruction predicts an earlier probe
* [`BANDWIDTH`](BANDWIDTH.md) — Recover short paths instead of listing improving exchanges
* [`BATCH_BASES`](BATCH_BASES.md) — Many matroids on one set of keys
* [`BATCH_CORRECTION`](BATCH_CORRECTION.md) — Correct many predicted bases on the same keys
* [`BATCH_COVER`](BATCH_COVER.md) — How far is a proposed basis from one legal batch?
* [`BATCH_DISTANCE`](BATCH_DISTANCE.md) — How many independent batches separate two orders?
* [`BATCH_GRAPH`](BATCH_GRAPH.md) — Which pairs of bases fit in one independent batch?
* [`BATCH_INTERVALS`](BATCH_INTERVALS.md) — Which comparisons work before we know their answers?
* [`BATCH_SELECTION`](BATCH_SELECTION.md) — Unordered selection on overlapping sets
* [`BATCH_UPDATES`](BATCH_UPDATES.md) — How a selection changes the possible batches
* [`BUCKET_GRAPH`](BUCKET_GRAPH.md) — Correcting guessed comparisons using only set extrema
* [`CAPPED_BATCH`](CAPPED_BATCH.md) — Recover only the predictions that are close enough
* [`CELL_SPAN`](CELL_SPAN.md) — Spanning true comparisons by alternating half samples
* [`CHOICE_RETURN`](CHOICE_RETURN.md) — Choosing the better direction at no asymptotic cost
* [`CHOICE_SPAN`](CHOICE_SPAN.md) — Choosing a comparison direction separately for every target
* [`CLOSURE_SPAN`](CLOSURE_SPAN.md) — Learning the consequences of true comparisons
* [`COARSE_GRAPH`](COARSE_GRAPH.md) — Find almost exactly the wrong guesses in linear comparisons
* [`COCIRCUIT_PROBE`](COCIRCUIT_PROBE.md) — Adaptive selection of arbitrary ranks and bounded-circuit requests
* [`CONTEXT_HEIGHT`](CONTEXT_HEIGHT.md) — Prepaying a few demands to merge pilot choices
* [`COUNT_CAPS`](COUNT_CAPS.md) — Cap the error in the counts, not in the assignments
* [`COUNT_COVER`](COUNT_COVER.md) — Distinguish changes of greedy counts without fitting their values
* [`DELETION_SPAN`](DELETION_SPAN.md) — One report survives every allowed deletion
* [`DENSE_PROBE`](DENSE_PROBE.md) — Adaptive minimum bases with bounded rank defect
* [`DROP_CODE`](DROP_CODE.md) — Count the drops, forget the prices
* [`DROP_MERGE`](DROP_MERGE.md) — Exact greedy increments priced by marginal drops
* [`EDGE_SCREEN`](EDGE_SCREEN.md) — Keep a sparse superset of the wrong comparisons
* [`FIRST_ERRORS`](FIRST_ERRORS.md) — Find the first k wrong predictions in a comparison list
* [`FREE_CHAIN`](FREE_CHAIN.md) — An arbitrarily long sorted chain is free
* [`GROUPED_PIVOT`](GROUPED_PIVOT.md) — Vertex covers with many copies of the same key
* [`GROUP_REPORT`](GROUP_REPORT.md) — Report a colour once, regardless of how many edges cross
* [`HEAVY_EXTREMA`](HEAVY_EXTREMA.md) — Sort only the keys answering many new queries
* [`HEAVY_KEY`](HEAVY_KEY.md) — A quadratic obstruction to signed rank forecasts
* [`HYBRID_CHARGES`](HYBRID_CHARGES.md) — Learning shared suspects without forecasting them
* [`IDEAL_DROPS`](IDEAL_DROPS.md) — Only marginal drops on legal prefixes count
* [`INTERVAL_SCREEN`](INTERVAL_SCREEN.md) — Recover a narrow graph despite hidden exceptions
* [`INTERVAL_WITNESS`](INTERVAL_WITNESS.md) — Two keys suffice to witness an unresolved submodular request
* [`JOINT_FOREST`](JOINT_FOREST.md) — One forest for a batch of matroids
* [`JUMP_HISTOGRAM`](JUMP_HISTOGRAM.md) — Comparing candidate bases without sorting the sample
* [`LABEL_LAMINAR`](LABEL_LAMINAR.md) — Hierarchical quotas on repeated keys, with no height dependence
* [`LABEL_SQUARE`](LABEL_SQUARE.md) — Predicting a basis when many elements share a weight
* [`LOCAL_ANCHOR`](LOCAL_ANCHOR.md) — Choosing a different sample in every block
* [`LOCAL_CORE_BILL`](LOCAL_CORE_BILL.md) — Pay for each prediction at its own scale
* [`MARKED_CUTOFF`](MARKED_CUTOFF.md) — Finding a boundary when only some keys can be tested
* [`MENU_RETURN`](MENU_RETURN.md) — Find the best forecast in each of many menus
* [`MIDDLE_PILOT`](MIDDLE_PILOT.md) — Sample the middles and reserve both endpoint assignments
* [`MOVING_CUT`](MOVING_CUT.md) — One visible obstruction per round
* [`OCCURRENCE_FILTER`](OCCURRENCE_FILTER.md) — Filter individual occurrences in an arbitrary matroid
* [`PAIRED_PROBE`](PAIRED_PROBE.md) — Probe both keys and choose the graph afterwards
* [`PARITY_COVER`](PARITY_COVER.md) — Choosing all three roles by binary equations
* [`PARKED_EXTREMA`](PARKED_EXTREMA.md) — Parking the few keys that can beat a forecast
* [`POSET_CUT`](POSET_CUT.md) — Reusing a public partial order in adaptive searches
* [`PREFIX_PROBE`](PREFIX_PROBE.md) — Searching unsorted lists for useful exchange comparisons
* [`RANK_BATCH`](RANK_BATCH.md) — One contraction measures prediction error up to the batch gain
* [`RARE_PROBE`](RARE_PROBE.md) — Failed probes pay for themselves
* [`RECTANGLE_SPAN`](RECTANGLE_SPAN.md) — Matching reports that survive later contractions
* [`REFRESH_SCREEN`](REFRESH_SCREEN.md) — Round the same two pointers again in each minor
* [`RESERVE_PRICES`](RESERVE_PRICES.md) — Searching for a prediction and a reserve together
* [`ROW_ANCHOR`](ROW_ANCHOR.md) — One sample gives every extension of a cover
* [`ROW_SKETCH`](ROW_SKETCH.md) — Pay for overlapping projections by total rank
* [`SAFE_PREFIXES`](SAFE_PREFIXES.md) — Protect every short prefix without finding its members
* [`SHARED_PILOT`](SHARED_PILOT.md) — Pay for a common set of demands once
* [`SHRINKING_SCAN`](SHRINKING_SCAN.md) — Learning adaptive lists that only lose options
* [`SIGNED_JUMPS`](SIGNED_JUMPS.md) — Repairing signed errors once for a whole tree
* [`SIGNED_SKETCH`](SIGNED_SKETCH.md) — Compress a repeated-key problem using signed ranks
* [`SLOPE_GAP`](SLOPE_GAP.md) — Two drops can still need almost every copy
* [`SLOT_MERGE`](SLOT_MERGE.md) — Dropping rows can unlock a whole subtree
* [`SPAN_BATCH`](SPAN_BATCH.md) — Spanning the heavier neighbours at logarithmic cost
* [`SPARSE_MAXIMA`](SPARSE_MAXIMA.md) — Correcting a sparse set of wrong maxima
* [`SPARSE_PACKETS`](SPARSE_PACKETS.md) — Repair by the number of wrong coordinates
* [`SUBMODULAR_PIVOT`](SUBMODULAR_PIVOT.md) — Choose one cover with a submodular cost
* [`TENT_REPAIR`](TENT_REPAIR.md) — Recurse on the marked keys too
* [`TOTAL_EXTREMA`](TOTAL_EXTREMA.md) — Two candidates suffice when the total price error is small
* [`TREE_CHARGES`](TREE_CHARGES.md) — A tree of charges for arbitrary suspect lists
* [`TRIPLE_SAMPLE`](TRIPLE_SAMPLE.md) — Sample the endpoints and keep every middle
* [`TRIPLE_TRIM`](TRIPLE_TRIM.md) — Pay for a middle or cover its two extreme lists
* [`TWIN_CUTS`](TWIN_CUTS.md) — Small circuits and whole-component pivots can stall together
* [`TWO_DROPS`](TWO_DROPS.md) — When two drops really do mean two copies
* [`UNION_CHARGE`](UNION_CHARGE.md) — When many projections keep picking the same winners
