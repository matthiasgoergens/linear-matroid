# Open research questions

This is a map of the live questions on main, including the unfinished
argument at the pause. It groups related variants by what would settle
them. For individual experiments use the [topic directory](notes/README.md)
or [filename index](notes/INDEX.md). The [log](notes/LOG.md) runs newest
first. [Status](STATUS.md) records earlier results in detail.
[Nearby conjectures](OPEN_PROBLEMS.md) has the separate literature
record. “Open” here means unresolved in this project. This is not a
new literature survey.

## What would decide the main question?

The input is a known finite matroid and one unknown strict order of
its n labels. Break weight ties by public IDs. Return the greedy
minimum basis, always correctly. All computation on the unweighted
matroid and the comparisons already seen is free, even exponential
search. The question is whether an absolute C buys **at most Cn
expected weight comparisons on every order**. The algorithm's coins
supply the expectation. A deterministic bound and a bound on total
machine time are separate goals.

The best general bound recorded here is the [future trees argument](notes/general/FUTURE_TREES.md),
O(n H log₂(2H)) for H = 1 + log* n. It gives a deterministic
approximation and a Las Vegas exact algorithm. This is a written
proof. We have neither a general linear algorithm nor a superlinear
lower bound in this model.

There are several equivalent ways to decide it. **One would suffice.**

| Test | What a positive proof must give |
|---|---|
| [Prediction and repair](notes/repair/PREDICT.md) | For rank r ≤ n/2, name r labels in expected linear comparisons, missing at most n/96 winners in expectation on each input. Dependence of the returned set is allowed. |
| [Ticket replay](notes/repair/TICKET_REPLAY.md) | For arbitrary rank, an unrestricted mask with at most 0.174n expected wrong bits in expected linear comparisons. Here both kinds of errors count. |
| [Report game](notes/prediction/REPORT_GAME.md) | Some fixed t > 0 for which every nonempty instance and every known prior admit an adaptive experiment with 𝔼[reports − 32 mistakes − t comparisons] > 0. Report any subset. Even very small positive gain suffices. |
| [Posterior movement](notes/prediction/POSTERIOR.md) | For every prior with total membership variance above n/192, get expected summed squared movement of the membership probabilities at least a fixed positive constant times expected comparisons, at positive cost. |

For a **negative** answer the report game gives a precise target.
For prices tending to zero, exhibit instances and priors on which
*every* comparison tree has nonpositive expected gain. Each finite
game can be written as a linear feasibility problem. A failure at
one fixed price only rules out a particular constant. No tested
finite size gives a stopping rule for the asymptotic problem.

The [winner-only game](notes/prediction/FLAT_GAME.md) further allows
strictly balanced instances with two complementary bases and very
small maximum prefix slack. It uses **128** per mistake and its own
support conditions. The [local record](notes/prediction/LOCAL_RECORD.md)
gives another set of necessary conditions on a hypothetical hard
prior, including interior marginals and small nullity and dual
nullity on relatively cheap scales. When combining reductions check
that the same prior carries all the desired properties.

## What remains in the sampling argument

[Sampling on cyclic flats](notes/projections/LATTICE_PILOT.md)
generalises [sampling both sides of a matching](notes/projections/SLOT_PILOT.md).
A common saturating basis is unnecessary. Each label can use deletion
if never lost on a meet, or contraction if never gained on a join.
The bound charges original cyclic height plus the number of conflicts,
with further allowances for submodularity slack. [A shared correction](notes/projections/PILOT_CORRECTION.md)
can replace arbitrarily many exceptions by one unit of variation.
Four crossing quotas force linear cost for this fixed certificate
even at height two. Can comparisons identify which cuts to keep
before sampling? Can we pay only for the height of the minor
actually being solved?

[Tilting the sampling probabilities](notes/projections/PILOT_TILT.md)
improves both cyclic height and shared-resource estimates. The
height bound is sharp for one pilot on disjoint uniform blocks.
Can we switch to local selection where the sampled counts fluctuate
most, or use the expected number of sensitive switches instead?

[Minimum-cost walks](notes/projections/LAYER_WALK.md) express the
sample error exactly as a minimum over nested sets. A fixed flag
can have arbitrarily many layers when their local errors add to
little. Can choosing the flag after seeing the sample yield a
general guarantee, or expose a useful alternative on costly orders?

[Cyclic pilots](notes/projections/CYCLIC_PILOT.md) bypass the uniform
comparison below for slices with short chains of nearly tight cyclic
flats and a cheap cover of the winners by prefix constraints. The
sparse test now needs only a first moment bound per large slice.
Can the dense test work without a short cover, or can the paid
height be replaced by the variation of the particular maximizers?

[Middle cuts](notes/projections/MIDDLE_CUTS.md) contains the calculation
and the open inequalities. Here is the intuition. Give each label a
number of reserved copies. Release a sample and ask where the copies
move. In a uniform block we simply fill the cheapest sampled labels.
In a general slice a rank constraint can prevent that. The cost is
exactly twice the **largest** excess over any constraint.

* [Local overload](notes/projections/LOCAL_OVERLOAD.md) controls small
  sets under a local nullity hypothesis. Apply it in the dual for
  complements of small sets. The remaining constraints can overlap
  arbitrarily.
* The dense sample predicts winners. Can we bound the maximum
  centred sampling error after subtracting the slack of each cut?
  The sparse sample isolates short fragments. Can we bound just the
  volume of large neutral sets, without estimating every wrong sign?
* Even with those estimates, where do the slices come from? Can
  [face screening](notes/prediction/FACE_SCREEN.md) find enough easy
  material for a profitable report while leaving hard pieces alone?
  Can one work at the scales actually guaranteed by the local record?
* [Unequal forecasts](notes/projections/WEIGHTED_GAP.md) allow different
  reservations on each label. [Quota grids](notes/projections/QUOTA_GRID.md)
  avoid a common denominator under a different structural hypothesis.
  Neither establishes a low-charge description for every order.
  The six-label example in the first note rules out replacing the
  total variation of a fixed forecast by its maximum deficit.

## Other routes to a general upper bound

These are possible strategies. Failure of any one of them need not
produce a lower bound.

### Spend fewer comparisons across levels

The general recursion can charge a label repeatedly. Can a prediction
earned at an earlier level excuse the label from a later test, with
a single charge for the resulting error? [Packed visits](notes/general/PACKED_FUTURE.md)
and [joint counts](notes/general/GROUP_FUTURE.md) give two ways to
measure the bill. [Packet dates](notes/general/PACKET_DATES.md)
explain why coding the splits alone can be expensive. For the
[future trees proof](notes/general/FUTURE_TREES.md), check that the
count of possible continuations still covers different choices of
public bases at different visits. This is a proof-audit task.

The mythos handoff proposed paying for comparisons by information
about a fixed O(n)-bit random variable, and for other batches by
the number of labels settled. The information budget works only
when the variable stays fixed along the experiment. What choice
makes one of the two gains always available? [Submodular pivot costs](notes/batches/SUBMODULAR_PIVOT.md)
can improve the error bill while still paying for every band.
The branch conjecture is a proposal, not a proved dichotomy.

### Compare competitors and use the direction learned

* **Preparation.** In the [possible-exchange graph](notes/exchanges/SWAP_COMPONENTS.md),
  edges are adjacent swaps still capable of changing the answer.
  Components are independent optimisation problems. Can O(n) expected
  comparisons leave a constant fraction of labels of bounded degree?
  We can then compare their incident edges and settle those labels.
  Disjoint two-element components take one comparison each.
* **Repeated keys.** Can we obtain [small true-input radius](notes/boundaries/KEY_WINDOW.md)
  at window O(v/m) on v labels with m keys, using O(v(m/v)^δ)
  comparisons for some fixed δ > 0? This is equivalent to an exact
  bound at that cost and sufficient for the ordinary conjecture.
  [Widening count bands](notes/repair/COUNT_BANDS.md) proves the converse
  for batches with one occurrence per key in each row.
  [Two price bounds](notes/repair/PRICE_BRACKETS.md) extend it to
  capacitated unions. [Weighted price intervals](notes/repair/WEIGHTED_BRACKETS.md)
  remove the visible volume term from the energy, even with widths
  below one. [Integrating integer edge labels](notes/repair/GRID_RANK.md)
  gives another test. Can a small first solve leave narrow count
  intervals given its whole answer? [Single-scale rounding](notes/lower-bounds/STAR_GRID.md)
  fails even on bipartite edge coverage if we charge each key its
  worst numerical error. [Refining rounded ranks](notes/repair/RANK_LADDER.md)
  handles projected sums with O(m) unweighted term rank in
  O(m log₂(2+v/m)) ordinary volume. [Aggregate loss](notes/lower-bounds/AGGREGATE_GRID.md)
  rules out such presentations universally, even with arbitrary
  hidden bits. Can every grouped rank be approximated by
  projecting a sum of terms with small squared increments? For arbitrary
  repetitions can we forecast win counts with total mean squared
  error O(v) at O(√(mv)) cost in comparisons and ordinary solver volume?
* **Can we halve counts?** [One approximate halving](notes/repair/HALF_COUNTS.md)
  with one percent expected total error would suffice for a power
  saving in ordinary solver volume. For each prior on orders, can
  some integer submodular function on the keys approximate half the
  greedy increments to that accuracy once v/m is sufficiently large?
  A [single subcollection](notes/repair/UNIFORM_HALF.md) works for
  bounded-rank sums of total rank O(v), even simultaneously on
  every order. At high ranks fresh sampling can do much better.
  [Recombination](notes/repair/REGROUP_CAPS.md) solves that obstruction
  by building different rows. [Lattice estimates](notes/repair/FLAT_SCALE.md)
  handle bounded cyclic height. Can we pay for only the parts of
  the lattice that obstruct rounding under the given prior?
  [Parity drift](notes/lower-bounds/PARITY_DRIFT.md) rules out
  correcting one globally rounded rank with submodular terms on
  either side of division. [Extreme extensions](notes/repair/EXTREME_EXTENSION.md)
  show that a single quota can hide every additive split while
  preserving the comparison problem. Can we reveal parts that
  round independently by lifting the rank to a larger domain?
  [Short projected paths](notes/repair/CHAIN_PROJECTION.md) permit
  arbitrarily long hidden chains. [First exits](notes/repair/LATTICE_COLOUR.md)
  give a sharp dimension bound on arbitrary lattices for monotone
  binary terms. Rank two defeats uniform control before projection.
  [Coupled walks](notes/repair/TIGHT_WALK.md) overcome this for
  each fixed order by charging the span of tight constraints.
  Does every grouped rank have a lift admitting independent
  rounding with small variation and small tight span?
  [Rigidity of flat prices](notes/lower-bounds/FLAT_RIGIDITY.md)
  rules out retaining every price on the flat lattice, even with
  further auxiliary variables. Can we instead use a different
  lattice or a nearby central objective?
  [Half-size minors](notes/lower-bounds/MINOR_HALF.md) can fail
  even with arbitrary decoding of the optimum. What changes of
  presentation suffice before sampling?
  [Binary orders](notes/repair/BINARY_ROWS.md) admit one adaptive
  occurrence per key for agreeing rows. [Five passes](notes/repair/ROW_VOTE.md)
  tolerate noise with linear error in minority mass. [Retirement](notes/repair/RETIRE_VOTES.md)
  gives O(m + √(mk)) solver volume and extra comparisons for arbitrary
  frequencies and minority mass k. Can we exploit this without
  a row presentation? [Shared quotas](notes/repair/QUOTA_CORNERS.md)
  suffice with a penalty for the hidden dimension. Removing that
  penalty would imply the square-root grouped converse.
  [Star splitting](notes/repair/STAR_SPLIT.md) avoids the repeated
  charge for incidence forests with O(m) hidden coordinates.
  [Two links](notes/repair/QUOTA_FRAME.md) give frame corrections
  for unit quotas. Can mixed unit pairs be solved directly? They
  represent exactly the gammoids when the rows have rank one.
  [Disjoint switches](notes/lower-bounds/DISJOINT_SWITCHES.md)
  require adaptive candidates for sparse inversion graphs.
  Can [shortlists](notes/certificates/SWITCH_LISTS.md) adapt to
  hidden degrees without paying for repeated scans?
  [Slot shortlists](notes/certificates/SLOT_LISTS.md) achieve
  O(n log₂(2+log* n)) under linear total matched positions and
  small component losses. Can we remove the extra factor?
  [Copying membership](notes/prediction/COPY_CUT.md) gives linear
  comparisons when few improving edges cross the winner cut and
  nonzero degrees are large. Can we handle intermediate degrees
  without describing every low-degree label?
  [Cut screening](notes/prediction/CUT_ATOMS.md) reaches the repair
  scale under expansion on small sets. [Hidden regions](notes/prediction/CUT_REGIONS.md)
  handle many expanding pieces for assignments. Can we decode
  the regions for arbitrary matroids without a local vote margin?
  [Fractional votes](notes/prediction/REGION_VOTES.md) suffice with
  dispersed coverage and low row error. Can we find such votes
  beyond the connectivity test? [Exchange lifting](notes/prediction/REGION_EXCHANGES.md)
  works for dispersed sums with interchangeable labels. Can we
  dispense with symmetry? [Restricted lists](notes/prediction/REGION_SLOTS.md)
  suffice under expansion. Can we choose a small menu of home
  assignments for sparse lists? [Cheapest claimants](notes/prediction/SLOT_PRICES.md)
  handle bounded lists and certify winners. Can we maintain
  inexpensive slot optimisation after contraction?
  [Middle copies](notes/prediction/MIDDLE_COPIES.md) obstruct an
  argument from support alone. [Pooled thresholds](notes/certificates/THRESHOLD_POOL.md)
  now handle n/P hidden blockers and n/P exceptions with linear
  comparisons for n bounded-rank requests of bounded clean load.
  There are no eligibility or price assumptions. Two phases of
  [revalidation](notes/certificates/REVALIDATE.md) with
  [cached union pilots](notes/certificates/CACHE_UNION.md) suffice.
  [Collision partitions](notes/projections/COLLISION_PARTITION.md)
  tolerate arbitrary repetitions within hidden bounded groups whose
  release answers have small total overlap after hidden deletions.
  Can we find such references cheaply or handle large groups?
  [Cut pools](notes/projections/POOL_CUTS.md) can use large blocks
  when two-sided reports have few duplicates.
  [Capped counts](notes/batches/COUNT_CAPS.md) now recover even
  whole partitions with few duplicates regardless of assignment errors.
  Can we generate menus containing a partition with both small
  overlap and inexpensive local solves?
  [Stable partners](notes/projections/STABLE_PARTNERS.md) resolves
  small mean complementary overlap by learning a pairing that works
  for every interleaving. Even [maximal overlap](notes/projections/MAX_OVERLAP.md)
  in both directions still contains the general problem.
  [Global windows](notes/repair/GUARD_WINDOWS.md) already compete
  with all choices of bases for the [cutoff bound](notes/projections/CUT_WINDOW.md).
  Can we prepare overlapping local tests with small total defect
  and a short list of undecided labels?
  [Joint guards](notes/repair/JOINT_GUARDS.md) charge missing comparisons
  by their incremental rank along a possible sequence of mistakes.
  Common order-statistic sweeps fail.
  [Adaptive tests](notes/repair/BINARY_TESTS.md)
  need strictly more in general, but cheap circuit tests suffice
  under a local deficit condition. [Strict-majority circuit tests](notes/lower-bounds/CIRCUIT_SUFFIX.md)
  can cost quadratic volume. Does O(m) ordinary volume
  suffice on every all-or-nothing promise with m keys?
* [Perfect exchange pairings](notes/rivals/CHAIN_RIVALS.md) control every cut of one chain. Can deterministic pairings keep every exchange at the same basis?
  [Shared paths](notes/rivals/FOREST_RIVALS.md) settle the worst loss
  for k laminar families with the exchange requirement. Can unrestricted
  incomparable pairs achieve a constant for two families?
  [Signature hierarchies](notes/rivals/SIGNATURE_JOIN.md) give a constant
  for two partitions and logarithmic loss for two trees before comparisons.
* [Two orders](notes/rivals/TWO_FLAGS.md) give a fixed list of r tests.
  Can we choose the lists cheaply so that few winners are missed?
  The [sharp √k bound for k chains](notes/rivals/LOG_PRICES.md)
  survives prior comparisons for [fixed fractional coverage](notes/rivals/CORE_RIVALS.md)
  when each set is an ideal. [Perfect pairings](notes/rivals/IDEAL_SPLIT.md)
  cost O(log³(2d)) on all ideals. Can we reach the square root
  logarithm or remove the dependence on d for two chains?
  [Assignment envelopes](notes/rivals/RIVAL_ENVELOPE.md) give a constant
  for two chains after sorting disjoint lists. Can the same analysis
  tolerate comparisons between lists?
* **Which rivals?** Can parallelism in random contractions, a failed
  verification or a group of local comparisons identify useful
  competitors? [Rivals](notes/rivals/RIVALS.md) and [the batch test](notes/batches/BATCH_COVER.md)
  give concrete versions. A single improving swap need not buy
  enough progress. A small [cover of failed tests](notes/certificates/PIVOT_COVER.md)
  can suffice without identifying the first blocker of each label.
* **Directed moves.** Can one choose feasible moves with a linear
  [weighted Hall score](notes/projections/FACE_FLOW.md)? [Directed rounding](notes/projections/DIRECTED_ROUNDING.md)
  preserves a score once obtained. A [staircase with one spare place](notes/projections/PAIR_SLACK.md)
  defeats the demand that all moves also work in reverse. Use the
  observed comparison before committing to the next step.
* **Cheap proxy.** Find a matroid N with a cheap solver such that,
  after preparation, O(n/(H log₂²(2H))) labels meet every still
  possible adjacent swap changing the signed difference between
  the two answers. [Anchor cover](notes/general/ANCHOR_COVER.md)
  then recovers the difference in expected linear comparisons.
  A swap changing both answers identically is harmless. The
  unresolved step in the latest Claude audit is constructing N
  and the transcript cheaply. The audit of the reduction assumes
  its cited subroutines.

### Sample, filter and repair

* Can we get a general Borůvka step that reduces rank in the balanced
  regime? [Karger filtering](notes/sampling/FILTER_LAW.md) already
  admits a structure-dependent exact law for fixed rank and nullity.
  A sample that is easy to solve and clears enough labels is the
  missing ingredient. Its size or density alone does not ensure this.
* Can random contraction, deletion and release give useful price
  **intervals** or one-sided membership guarantees? [Half releases](notes/projections/HALF_RELEASE.md)
  measure excess movement. [Reservation paths](notes/projections/RESERVATION_PATHS.md)
  characterise an exact special case. [Clone sampling](notes/projections/CLONE_SAMPLE.md)
  explains how even a small constant-density sample can encode the
  whole problem. Charge the sample solve as well as the filter.
* Can lazy pivot buffers or a tree of releases keep a summary that
  supports linear-cost extraction on demand? Requiring all intermediate
  answers can reveal a sorted sequence. [Lazy pivots](notes/pivots/LAZY_PIVOTS.md)
  and [continuation minors](notes/boundaries/CONTINUATIONS.md) specify
  different information requirements. State which answers are observed.
* Can [sparse count repair](notes/repair/PRICE_ROUNDS.md) be made cheap
  enough to tolerate substantially larger errors? It costs O(n + Fk)
  for total absolute count error k and F of order H log²(2H).
  One total per key can encode many bases. A method charging each
  wrong occurrence separately loses cancellations.

### Find or rule out a hard distribution

[Order entropy](notes/entropy/ORDER_ENTROPY.md) and [independent keys](notes/entropy/PRODUCT_EXACT.md)
give tractable regimes. The difficult case may have correlations at
many scales. [Uniform tables of orders](notes/prediction/ROW_VARIANCE.md)
give a quantitative test of the difference between learning the row
and learning the basis. A small output, a short certificate given
the answer, and a linear verifier do not by themselves construct
a cheap search tree.

[Scan rounds](notes/lower-bounds/SCAN_ROUNDS.md) force growing
adaptivity at linear charge in the specified model, even on binary
instances. [Local solvers](notes/lower-bounds/LOCAL.md) give another
restricted lower bound. A proposed lower bound for the main question
must survive unrestricted adaptive comparison trees, including
algorithms switching methods midway. [Binary lower bounds](notes/lower-bounds/BINARY.md)
concern constants in linear bounds.

## Structural and algorithmic side questions

| Question | Starting point and remaining distinction |
|---|---|
| How far do minor reductions go? | [Highly connected minors](notes/structure/MINORS.md) and [Grace–van Zwam 4.2](notes/structure/HYPOTHESIS.md) give a conditional route for proper minor-closed binary subclasses. Prove the needed statement, refute it, or bypass it. All binary matroids remain a separate target. |
| Can graphic and quota solvers be combined more generally? | [Slot substitutions](notes/structure/PORT_BRANCH.md), [submodular tables](notes/structure/TABLE_PROBES.md) and [selective meld](notes/heaps/SELECTIVE_MELD.md) handle several interfaces. Can one handle growing interface width without a logarithmic charge, or characterise a useful larger class? |
| Can local near-sorting replace sorting? | [Global drains](notes/heaps/DRAIN_GREEDY.md) give prefix containment for unordered report sets. [Rival drains](notes/layouts/RIVAL_DRAIN.md) use local structure. Choose groups, orientations and the next minor adaptively. A first report need not reveal whether an item was deleted or corrupted. No lifetime bound on corruptions is available. |
| Can online soft heaps be simpler? | Seek a small randomised first-report implementation with a proved comparison and work bound. It must respect the prefix guarantee, including delayed reporting. The [offline elementary algorithms](notes/heaps/HEAPS.md) do not provide this online interface. |
| What can be added to meld? | [Online Sync Heap](notes/heaps/MELD_SYNC.md) has deterministic O(n + d log(1+k)) total cost with d silent deletions and k observations. The matching worst case already occurs with one queue. [Rank splits and shared views](notes/heaps/SPLITS.md) distinguish a sorting obstruction from failure of the matroid interpretation. The latter alone gives no time lower bound. |
| Does linear total row variation suffice? | [Run counts bound packing depth](notes/ideals/RUN_PACKING.md), settling bounded p-th moments for p > 1. [Batched comparisons](notes/ideals/RUN_BATCH.md) give linear cost at fixed tree depth and [length bands](notes/ideals/RUN_BANDS.md) give O(n log(2+k(n))) on paths with linear total runs, where k is a slowly growing iteration diagonal. Can a sparse public graph eliminate the remaining dependence on k? |
| Can we route exchanges cheaply? | [Public networks](notes/ideals/RUN_NETWORK.md) suffice if each order can activate paths covering all exchanges while every active path respects that order. [Hidden translations](notes/lower-bounds/NETWORK_SHIFT.md) force quadratic backward records and at least order n log n wires at any depth. Can adaptive comparisons select the network economically? |
| How general can quotas be? | [Compatible DAG supports](notes/heaps/DAG.md) reduce to a laminar tree by complementing supports at fixed cardinality. Identify broader tractable crossing patterns and specify whether they still describe bases. |
| Can arbitrary priced slot windows be handled in linear total work? | Compulsory unit jobs have interval windows and costs belong to slots. [Peeling](notes/heaps/SLOT_LAYERS.md), [transposed laminarity](notes/heaps/SLOT_TRANSPOSE.md) and [a common cut](notes/heaps/SLOT_PIVOT.md) give special cases. Include matching reconstruction and feasibility in the bill. |
| Can the elementary MST approach be simplified further? | [Full arrays](notes/graphic/MST_FLUSH.md) and [the root test](notes/graphic/MST_ROOT.md) already remove the runtime soft heap in the written construction. Identify which part can replace the external tiny-tree comparison theorem in a self-contained proof. |
| Which longstanding conjectures remain? | [Literature notes](OPEN_PROBLEMS.md) and [Gabow computations](gabow/README.md) separate prescribed exchanges from extending an arbitrary first swap. They also track cyclic orderability, Rota, set maxima, sparse paving, median constants and girth. Check the dated references before claiming a current literature result. |

## Proof and publication backlog

1. **General bound.** Audit the recursive counting argument and
   formalise the end-to-end predictor and exact repair in the same
   comparison model. The quoted general bound is a paper argument.
2. **Hidden slices.** Connect the Lean arithmetic to the union rank
   formula, random sampling, simultaneous fragment recovery and
   the final call to repair. The [weighted gap](LinearMatroid/WeightedGap.lean)
   and [local overload](LinearMatroid/LocalOverload.lean) files prove
   ingredients. They do not prove the whole algorithm.
3. **Heaps.** The [direct Lean implementation](FORMAL.md#direct-recursive-implementation)
   has a proved 35n bound on its query counter. A separate proof
   obligation is to enforce that every oracle call is charged,
   for example by constructing a decision tree with that bound.
   [Linear charged work](notes/heaps/RAM.md)
   has an explicit cost model. Remaining work includes the full
   [two-heap recursion](notes/heaps/TWO_HEAPS.md) and an executable
   array refinement of the online meld analysis. Keep the query
   count, charged work and machine implementation claims distinct.
4. **Papers.** Keep [offline selection](paper/selection.pdf) and
   [exchange components](paper/components.pdf) independently readable.
   The central claims are linearity for the stated classes and the
   decomposition theorem. The conjectural preparation step, broader
   interfaces and general comparison problem need their own proofs
   before being promoted into those claims.
