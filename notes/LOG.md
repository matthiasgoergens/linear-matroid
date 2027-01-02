# Research log

[Sharing a cut without a field](repair/ANCHOR_SQUARE.md) proves the joint connectivity identity for two contractions and gives a two-filter algorithm for any mixed deletion and contraction proxy.

[Two quotient filters over any field](repair/MATRIX_REPAIR.md) give coefficient 4 under the original block condition for representable matroids. A refinement inequality nests the scales for all matroids.

[Solve one order and sample the other](repair/ORDERED_REPAIR.md) gives a linear comparison criterion with coefficient 4 using summed costs of ordered slices.

[Three copies after patch closure](repair/SMALL_PATCH_COPIES.md) forces simultaneous cut duplication at an optimal block size, even after arbitrarily many small endpoint solves.

[Three copies of every future cut](repair/CUT_COPIES.md) shows that both samples and the residual can retain every coarser cut simultaneously, even with arbitrarily high connectivity.

[Sending samples two stages ahead](repair/JUMP_REPAIR.md) lowers the interaction coefficient to √24 and gives a matching limit for full binary accounting.

[Five calls spend three cuts](repair/DIAGONAL_REPAIR.md) lowers the sufficient interaction exponent from √32 to 4√log₂ 3 by averaging the same future cut across all descendants.

[Many exchangeable lists](entropy/CUBE_SEARCH.md) give an exact solver with one information bound for all adaptively chosen minors.

[Exchangeable lists](entropy/EXCHANGE_VIEWS.md) force rare agreement between sparse suborders even when every matched pair can be swapped independently in a basis.

[Two forecasts per group](prices/BRACKET_LISTS.md) give deterministic comparison progress from hits anywhere in the reported intervals. On hypothetical hard priors a sublinear number of common slots carries nearly all the search information.

[Unordered comparison pairs](entropy/PROBE_DICTIONARY.md) carry almost the entire adaptive transcript on hypothetical hard priors when a vertex cover can be sorted cheaply. Even a candidate list using the optimum captures only sublinear surprise if fixed before the search.

[Hindsight cuts](pivots/HINDSIGHT_CUTS.md) lets one sublinear forecast serve arbitrary later interval cuts in every summand of a prepared matroid close to the true optimum.

[Sublinear bucket entropy](pivots/SPARSE_ADDRESSES.md) removes the conditioning on the optimum from a sparse forest code. On the paid critical prior, sublinear comparisons predict almost all addresses in a tower of buckets.

[Searching only the pins](pivots/GRID_OMISSIONS.md) extends sparse access to a tower of buckets on the one-sided paid prior. Linear comparisons on a vanishing fraction of labels predict almost all addresses.

[Whole bucket addresses](pivots/GRID_PINS.md) from sampled labels cost one error per misplaced label. The paid critical prior permits any grid with log bucket count little-oh of the cubic game parameter.

[Positive pins](pivots/PREFIX_PINS.md) recover price prefixes from sampled members alone, or a dual restriction yields profitable winner reports. On paid critical priors a sparse sample predicts almost all addresses in a slowly growing grid.

[Thinning near-tight sets](sampling/CORE_THINNING.md) shows how to turn a nearly break-even half-sample with many dependencies into a profitable smaller sample, choosing the rate from ranks alone.

[Unmarked groups](sampling/POOL_CREDIT.md) suffice in a prescribed direction with mean half-sample rank below a quarter of expected group size. Allowing an arbitrarily small constant fraction of exclusions permits either direction.

[One local question](sampling/MASS_CUT.md) is equivalent to linear comparisons. Mark 78% in each direction and seek any safe group of marked labels of rank at most 14% of its size, paying by output size.

[Fractional pools](sampling/FRACTIONAL_POOLS.md) allow overlapping safe groups at a 29.15% weighted rank budget. Odd-cycle examples pass this test and fail the earlier single-pool test on the same transcript.

[Complementary pools](sampling/SEED_POOL.md) allow a direction chosen after comparisons at three separate prices. A rank-two seed on the Vámos matroid costs rank three on the original targets, but switching halves keeps rank two.

[Graph pools](sampling/GRAPH_POOLS.md) separate a 16% prediction error from a 30% minimum safe rank on any half. A second batch of comparisons bypasses this rank obstruction.

[Union rank](sampling/UNION_RATES.md) controls squared forecast changes and lowers sufficient two-base retention to 70.1%.

[Two matched experiments](sampling/TWO_SLOPES.md) lower sufficient retention to 70.45%. A joint rank inequality pays for forecast reversals when the second multiplier depends on the first forecast.

[Matched switches](sampling/MATCHED_CUBE.md) on a binary two-base matroid can force every new matched rate vector far from the previous one, for arbitrarily many rounds. The choice of starting fixed point matters.

[A binary cube](sampling/RATE_CUBE.md) lets one matroid switch between all coordinate pairings. It disproves uniform stability even for fixed product samples. [Steeper sampling rates](sampling/STEEP_RATES.md) would give 69.5% sufficient retention with stability only at matched rates.

[Using certificates inside the sample](sampling/POOL_FEEDBACK.md) lowers sufficient two-base retention to 70.5%. A nested call on a reversed dual pool saves exact request volume.

[Editing the matched sample](sampling/BAND_EDIT.md) crosses the 70.94% scalar barrier. Coupling two product laws while paying for one yields 70.938% sufficient retention.

[Predicting only uncertain sample bits](sampling/TRIM_REPLAY.md) lowers sufficient two-base retention to 70.95%. A two-point obstruction rules out 70.94% from these scalar constraints for all nondecreasing rates with nonincreasing rate-to-survival ratio.

[Bounded insertions](sampling/DEEP_VICTIMS.md) find almost every sample-sensitive survivor at arbitrarily small additional recursive volume. The sufficient two-base retention threshold is now 71.1%.

[Hidden price cuts](sampling/BUCKET_PATCH.md) allow arbitrary certified pools with undisclosed comparisons. The optimal score splits exactly across ordered buckets, with a sharp rank and corank bound on disclosure gain.

[Outward rounding](sampling/OUTWARD_CUTS.md) separates the predictor from the certified rejection pool. The pool can have any positive constant fraction and unknown group cutoffs.

[Unknown group cutoffs](prediction/GROUP_CUTS.md) can be learned with expected O(gd) wrong bits in O(n log(2g)) comparisons when the best g prefixes miss d membership bits.

[Three shared price cuts](projections/QUOTA_FORECAST.md) solve batches of random projections on a binary family where [every bounded local release](projections/MOVING_BAND.md) still leaves the quadratic smoothing error.

[Sibling pools](projections/SIBLING_POOL.md) share the next level’s training rows across colours. The release search now grows as every second Fibonacci number in the witness size.

[Shared pools](projections/POOL_RELEASE.md) reduce the search cost for h-row releases from a factor of 5^h to 3^h by contracting each child’s certified nominees before the common solve.

[Matched sampling rates](sampling/MATCHED_RATES.md) use posterior survival probabilities to lower the sufficient two-base retention fraction to 72.7%.

[Selective sampling](sampling/SELECTIVE_TILT.md) bounds what a smaller paid sample can reveal about a fair filter and what confident forecasts buy before sampling.

[Quarter rank](sampling/QUARTER_FEEDBACK.md) forces a stable Karger filter and two hard forecasts on the exact record prior, one before and one after the sample solve.

[Exact feedback](prediction/FEEDBACK.md) prices successful approximate forecasts of adaptive requests even when every earlier optimum is disclosed.

[Climbing price intervals](prediction/WINDOW_LIST.md) tests large lists in linear comparisons when matching a child leaves few distinct predictions on its parent.

[Shared membership checks](prediction/SHARED_CHECKS.md) select among L masks at fixed additive accuracy with O(n log log(4L)) comparisons and bound advice on hard priors.

[Cluster prediction](prediction/CLUSTER_TEST.md) adapts exact repair to the mass near the answer. A sequential test bounds rare prediction successes on hard priors.

[One random anchor](prediction/ANCHOR_BALLOT.md) gives a linear cost tournament for approximate bases and an exact expected bound that adapts to each candidate’s error and public weight.

[Common pivots](prediction/COMMON_PIVOT.md) charge a constant per hidden deletion for two-sided extrema. A uniform matroid rules out small fixed flat libraries even with arbitrary thresholds.

[Sampling requests](prediction/BLOCKER_SAMPLE.md) uses two transversal bases to find distinct extrema behind a growing hidden set of blockers.

[Voting with flats](prediction/FLAT_VOTES.md) handles the translation orders with arbitrary outsider weights by one batch of set maxima.

[Translation matchings](prediction/SHIFT_POOL.md) force nearly quadratic fixed pools even with 4k+1 prescribed anchors. The same orders admit a linear adaptive test.

[Private masks](exchanges/MASKED_ROWS.md) remove the description of active rows from the posterior test. [Fixed stakes](prices/FIXED_PROBE.md) make signed deadline search and sparse signed prediction deterministic.

[Exempting safe columns](certificates/STAR_ODDS.md) reduces the symmetric deletion factor to 1.455 for column degree two.

[Sampling a flat](graphic/FLAT_SCREEN.md) competes with the minimum rank of delays in hindsight. A small-rank set can absorb overloads across many cells.

[Screening by grounding class](graphic/CELL_SCREEN.md) removes the fixed column width bound. The joint delay and overload prediction costs at most twice the true pooled excess in errors.

[Pooled row loads](graphic/POOLED_ROWS.md) use sparse prefix search to solve a new order. The prediction loses at most twice the rank of delayed columns plus the excess over two occurrences per row averaged in each grounding class.

[Rank-only sparse search](exchanges/RANK_SPARSE.md) handles any fixed number of endpoints on arbitrary matroids under the prefix hypothesis. Tree bipartition bounds even infeasible speculative trials.

[Sparse endpoint search](exchanges/SPARSE_ROUTE.md) finds the longest prefix spanned by any fixed number of rows over any field in expected linear comparisons. The first failed smaller budget determines the coefficients.

[Rank-only pair search](exchanges/RANK_PAIR.md) optimises every endpoint pair request in expected linear comparisons on arbitrary matroids. Query-specific contractions share one search on parallel classes.

[Pair search](exchanges/PAIR_ROUTE.md) finds the best two endpoints for every deadline probe in expected linear comparisons on represented matroids. It uses one split per date and allows arbitrary fields.

[Deadline probes](exchanges/DEADLINE_PROBE.md) choose the best predecessor support for each proposed endpoint pair in three batches. One request per row can beat all pairwise links.

[Deadline trees](exchanges/DEADLINE_TREE.md) use a maximum spanning tree to choose predecessor rows and propagate later prices. A chain can increase three reports to all k.

[Third-neighbour deadlines](exchanges/THIRD_DEADLINE.md) certify changes on arbitrary matroids with one two-contact solve per orientation. Two matchings at the optimum bound the errors, even for dense changed graphs.

[Port nominations](exchanges/PORT_NOMINEES.md) bound distinct false nominees by one deletion. Bounded popularity of losing outsiders in the first three choices suffices for linear comparisons.

[Rank loss in lifted screens](exchanges/SCREEN_DEFECT.md) bounds the number of distinct failures across all projected bases. A binary clique separates this bound from the local triple count.

[Overlapping screen trees](exchanges/SCREEN_TREE.md) charge failures to nested histories in one vertex-connected region. A pair can switch sides at a separator with linear total overhead.

[Freezing failed screens](exchanges/FROZEN_SCREENS.md) forces later failure rows to avoid every previously frozen triple. The new bound charges the number of failed blocks and covers dense overlapping contact sets.

[Balanced path cancellation](exchanges/PROJECTION_PORTS.md) isolates at most twice the deficit in exposed path ends. Linear cost follows when pairs with a possible third contact have bounded strength, allowing dense clean regions.

[Cached projection forests](exchanges/PROJECTION_CACHE.md) charge certified changes once and give linear cost under a bounded-load assignment of interior neighbours, with arbitrary additional common contacts.

[Projection extensions](exchanges/PROJECTION_FAN.md) halve the uncertified count up to degree excess in the original improving graph. The bound is sharp on subcubic binary graphs.

[Projection paths](exchanges/PROJECTION_ROUTES.md) give a linear prediction with at most twice the packing of disjoint paths between opposite unknown changes plus two errors per overflowing change.

[Surviving nominations](exchanges/NOMINATION_CHAINS.md) give sorted paths and a degree-free cache. Even with only Θ(√n) leaves, binary rank-profile matching can require Ω(n log n) comparisons.

[Cached parallel blocks](exchanges/ACTIVE_BLOCKS.md) allow arbitrary contacts at common labels. Bounded simultaneous reciprocal pivot count suffices for linear cost on active paths and cycles.

[Caching reciprocal pivots](exchanges/ACTIVE_PIVOTS.md) gives expected linear comparisons when every label has at most two improving exchanges with changed labels. Inactive exchanges may be dense.

[Parallel witness blocks](exchanges/PIVOT_BLOCKS.md) avoid restarting on failed projections. With k changes per shore and D possible claw centres the bound is O_ε(n + k D^ε) on paths and cycles.

[Lifting the witness screen](exchanges/PIVOT_CLAWS.md) charges retries to disjoint three-contact stars in the original graph. Bounded packing gives linear comparisons even with arbitrarily many third contacts.

[Projecting paired witnesses](exchanges/PIVOT_SCREEN.md) gives expected linear comparisons with arbitrary overlap of double attachments. Only cheaper changed neighbours count at a common row, and dually at a common column.

[Three rows cancel two columns](exchanges/PIVOT_TRIPLES.md) removes the multiplicity charge for double attachments and gives a stronger small-subgraph criterion.

[Pairing repeated nominations](exchanges/PIVOT_ENDPOINTS.md) gives expected linear comparisons on paths and cycles of changes with sparse double attachments, even with arbitrarily many single attachments.

[Certified pivots](exchanges/CHANGED_PIVOTS.md) give expected linear comparisons on bounded difference components and O(n log₂(2 + log* n)) on paths and cycles, with no promises on other orders.

[Star partners](exchanges/STAR_PARTNERS.md) disprove the universal partner entropy condition and prove a sharp logarithmic limit on separated candidate families with little exchange reuse.

[Private spectral tests](exchanges/PRIVATE_SPECTRAL.md) hide designated reversals from simultaneous private lists and give a conditional partner entropy test for arbitrary matroids.

[Shared window seeds](packets/WINDOW_SEEDS.md) give the sharp Θ(n + n log(D+2)/t) cost of one-batch prediction on noisy binary shuffles with at most t possible batches.

[Window votes](packets/WINDOW_BATCH.md) use fewer than 3n nonadaptive random comparisons for expected O(d) error on noisy binary shuffles of any matroid. Fixed batches need Θ(n log(D+2)) for a deletion budget D.

[Dyadic prices](exchanges/DYADIC_PRICES.md) separate fractional products from sorted rows on simple connected binary matroids. The sharp cap on a product contribution is logarithmic on this family.

[Switch advice](lower-bounds/SWITCH_ADVICE.md) proves a linear tradeoff between preliminary comparisons and bits beyond the answer for both posterior prediction criteria, even on connected binary matroids.

[Switch prices](lower-bounds/SWITCH_PRICES.md) proves a sharp Θ(log log n) extra advice bound for fractional lists on a transversal family and gives deterministic matching discovery.

[Posterior row probes](exchanges/POSTERIOR_ROWS.md) allow input-specific prices and sparse forecasts. For single comparisons a fractional overlap condition suffices without any record size bound.

[Variation within a row](exchanges/ROW_VARIATION.md) bounds repeated charges by rank and supports unequal probe budgets. A binary family attains the bound with arbitrarily many errors on one forecast.

[Intersecting losses](exchanges/HALL_INTERIOR.md) gives a hyperplane criterion for one-sided matching and a prediction bound for arbitrary skipped edges. Two prefixes can beat any single rank bound by an unbounded factor.

[Independent representatives](exchanges/HALL_PREREQ.md) give a rank bound on Hall tests and on errors from skipped rows. Common winners keep themselves.

[Passing charges forward](exchanges/HALL_SPREAD.md) — Distinct winners above the partners suffice for every Hall test. A separate transcript bound charges predicted winners above skipped labels.

[Reordered nested scans](exchanges/SCAN_BARRIER.md) can lose nearly half the targets on connected binary matroids even with independently chosen orders. Separate witnesses match everything.

[Nested scans](exchanges/NESTED_SCANS.md) fail for three targets on seven binary columns. One swap repairs the example. Reordering the second answer cell also strengthens the single-cycle obstruction.

[Reverse basis scans](exchanges/HALL_REVERSE.md) give distinct partners and forced comparisons. A five-label binary example defeats every pivot choice for the public exchange requirement.

[Two targets always have distinct partners](exchanges/HALL_PAIR.md) in arbitrary rank. Lean verifies the full two-scan proof. Together with the two-winner result this proves one-sided matching through rank five.

[Hall cuts into minors](exchanges/HALL_CUT.md) force a crossing dot at every proper ideal of a smallest disjoint or antichain obstruction. This reduces the two-target search to orders with just two minima.

[Single-cycle Hall obstruction](exchanges/HALL_LOOP.md) uses overlapping branches. A minimal unicyclic failure needs a later losing exchange neighbour of the latest cycle column, before a column off the cycle.

[Acyclic Hall incidence](exchanges/HALL_FOREST.md) forces an auxiliary matching in arbitrary rank. Recursive scans handle branching and arbitrarily long paths. Removing k columns to reach a forest costs at most k partners.

[Many protected insertions](exchanges/HALL_STAR.md) exclude an arbitrary-rank family of Hall obstructions. A minimal failure needs at least two columns with multiple remaining ancestors.

[One-sided matching through rank four](exchanges/HALL_TWO.md) removes maximality. Any three nonpartners together need at least three remaining weak ancestors. Lean checks the protected insertion and final contradiction.

[Three nonpartners and two maximal winners](exchanges/HALL_TIMING.md) proves the Hall inequality for a test leaving two maximal winners. Lean checks the timing and final rank steps.

[Adjacent swaps in a Hall test](exchanges/HALL_SWITCH.md) let different groups of nonpartners use separate orders. Lean checks the swap witness and injection. Any failure needs a connected deficient set of at least three columns.

[Local Hall tests](exchanges/LOCAL_HALL.md) need delay only across possible exchanges between winners. Lean checks the stronger inequality. A connected graphic family separates the nesting tests by a linear gap.

[One-sided Hall matching](exchanges/HALL_DELAY.md) holds when the first answer order restricted to its winners is an interval order. Omitting rows to achieve nesting bounds the matching defect. This lets a prediction skip a small exceptional vertex set.

[Partial Hall failure](exchanges/PARTIAL_HALL.md) on eight ternary columns. A comparison order certifying two winners gives them only one shared partner. All six full answer cells in the example permit the desired matching.

[Opposite answer comparisons](exchanges/ANSWER_ROWS.md) pack one possible exchange per lost winner with at most one edge on each sorted star. A hard answer law of information rate b would force fractional row density Ω(log(1/b)/b). Six binary columns rule out a two-sided matching.

[Directed probes](exchanges/DIRECTED_PROBES.md) remove the logarithm from exchange row covers. One O(s+D) round with D rows and s ambiguous labels settles at least a quarter. The same comparisons work in the reversed dual.

[Orienting exchange rows](exchanges/ORIENTED_ROWS.md) lets either endpoint host each edge. Linear hereditary row cover size gives deterministic linear comparisons. The fractional obstruction has large weighted degree everywhere yet at most unit mass on every sorted star.

[Local sorted rows](exchanges/LOCAL_ROWS.md) give deterministic O(nk log(2k)) additional comparisons when each possible-exchange neighbourhood has width at most k. For arbitrary targets, two passes bound the entire uncertainty set using only incoming row covers.

[One bit per competitor](exchanges/CHAIN_LOSERS.md) eliminates the bridge charge entirely. A sorted chain with m possible competitors needs at most bm probes to leave at most 2m/b undecided memberships. The probes use only incident possible exchanges.

[Local chain certificates](exchanges/CHAIN_BRIDGES.md) charge only possible competitors and labels between competitors whose exchange partners occur in reverse or equal order on the chain. These are exactly the slots that must vary to preserve the exchange orientations. Overlapping chains with linear total charge can be processed together.

[Sampling targets with their prerequisites](sampling/PACKET_SURPLUS.md) certifies all but b/p targets in expectation for joint price b. A single paid solve can omit the largest bundles after assigning each requested label to its first sampled user. A projective plane example gives positive surplus even with long individual certificates.

[Contraction from row maxima](adaptive-tests/ROW_CONTRACTION.md) turns a relaxation answer Y into a smaller problem on Y with certified winners. The exact worst error given the ordered maxima equals the least universal contraction size. Even unsorted maxima cut a staircase bill from m to one.

[Disjoint cycles across blocks](adaptive-tests/CYCLE_PACKING.md) count the exact worst greedy gains from relaxing a frame operand. Sparse unions admit linear expected comparisons when the total packing number is O(n/(H log²(2H))) at constant block size, H = 1 + log* n.

[Unions of frame matroids and their duals](adaptive-tests/FRAME_ROUTES.md) take n·2^O(√log H) expected comparisons for linear total incidence, H = 1 + log* n. Subexponential power growth inside each operand gives linear comparisons even with arbitrary overlap.

[Interaction versus comparison rate](repair/INTERACTION_RATE.md) gives linear expected comparisons when block interaction decays as any inverse power greater than one of log-star. Padding locates the critical power of the actual comparison rate. A [sharp schedule](repair/LOG_SCHEDULE.md) settles every fixed logarithmic correction in the square budget.

[Scalar blocks](lower-bounds/SCALAR_BLOCKS.md) raise the binary first-guess bound to a positive power of N for any fixed advantage, even under the flat-game promises. One coordinate change preserves strict balance.

[Hidden affine fibres](lower-bounds/HIDDEN_FIBRES.md) force 2^Ω(√log n) expected comparisons for one binary membership guess with any fixed advantage. Over growing fields the exponent approaches 1/4 at high constant confidence.

[Parallel filters](adaptive-tests/EXTREME_ROUNDS.md) take Θ(1 + n/(h + log(q+1))) rounds for q nullity-h probes per round. Even binary matroids under random order attain the lower bound.

[Basis filters](sampling/FILTER_HITS.md) have an exact worst residual given by a neighbourhood formula. A two-label extension hides any matroid from a specified basis, even over the same field.

[Pure filter answers](sampling/FILTER_ORDERS.md) leave every order of the unclassified labels possible. Basis pairs give an exact test for choosing the filters, and the residual diameter gives the optimal prediction error.

[Three-corner repair](repair/CORNER_LINK.md) makes at most twice the minimum separating connectivity in bit errors, sharply. Recovering the answer given the two side solves is equivalent to low-rank optimisation.

[Forcing confident guesses](repair/POLAR_REPAIR.md) raises the sufficient posterior variance threshold to 0.11554 per label. Three overlapping solves recover a forecast whose mistakes share a budget with the displacement caused by forcing.

[Group count risk](prediction/GROUP_RISK.md) adds exactly on direct sums for random bins. An arbitrarily slowly growing number of bins recovers the worst individual prediction cost at every comparison price.

[Estimating one sum](prediction/SCORE_WINDOW.md) to error o(√N) with constant success, or predicting its sign with vanishing error, suffices for linear optimisation.

[A single carry bit](prediction/CARRY_BIT.md) captures exact basis optimisation with the same comparison constant, even for arbitrarily slowly growing tag lengths.

[Cut parity](prediction/CUT_PARITY.md) turns a weak guess on a random half into exact counts and component separation for any prescribed cut.

[One parity bit](prediction/PAIR_PARITY.md) suffices for arbitrary matroids. Guess whether a random matching has oddly many pairs with both endpoints in the optimum.

[Parity groups](prediction/PARITY_GROUPS.md) reduce general optimisation to beating chance on a slowly growing number of random group parities.

[Random linear targets](prediction/LINEAR_TARGETS.md) reduce exact binary matroid optimisation to any fixed prediction advantage for preferred solutions of binary linear equations.

[Confidence repair](repair/CONFIDENCE_REPAIR.md) corrects individual forecasts at their log loss. [Counting bases](sampling/BASIS_VOLUME.md) uses O(ln b) expected solver labels through the maximum basis distance.

[Low-rank windows](general/WINNER_WINDOW.md#low-rank-via-shared-arrival-records) pay only the sampled fraction of the full arrival volume for exact winner batches.

[Arrival volume](sampling/ARRIVAL_VOLUME.md) prices recursive Karger solver inputs at Θ(r + ln b) for b bases and gives a structure-sensitive comparison bound.

[Winner windows](general/WINNER_WINDOW.md) sample s exact winners with equal marginals in optimal worst-case O(n + s R(s)) expected comparisons at half rank.

[The first batch](general/FIRST_BATCH.md) predicts s arbitrary membership bits in O(√(ns) + s R(s)) expected comparisons and shows the second term is necessary.

[Batching field reports](lower-bounds/FIELD_BATCH.md) gives a comparison tradeoff for any batch size, sharp for large batches, and reduces the one-report upper bound.

[Scrambled field symbols](lower-bounds/FIELD_REPORTS.md) force polynomial startup cost for one reliable guess while the promised basis takes sublinear comparisons.

[A hidden boundary on a torus](lower-bounds/TORUS_REPORTS.md) forces logarithmic expected comparisons for one reliable membership guess, even with full adaptivity.

[Overlapping envelopes](cuts/ENVELOPE_COVER.md) allow incompatible orders on different groups and give a fractional prediction rule with unrelated reference bases.

[One model for many orders](cuts/CUT_ENVELOPE.md) compiles one-sided comparisons into a direct sum with a certified loss for every release.

[Matching release changes](layouts/RELEASE_HALL.md) tests a partition by one random cut and weakens the tree hypothesis to an order-specific bound.

[Transferring forecasts across cuts](layouts/MASK_SCALE_TRANSFER.md) extends the layout area bound to trees and gives linear comparisons under a uniform budget over bases.

[Moving cuts through blocks](layouts/BUFFERED_LAYOUT.md) uses three-block forecasts and charges rank only for exchanges reaching past an intervening block.

[Overlapping groups](projections/NOMINATION_DEADLINE.md) retain the logarithmic saving with an additive penalty for missed winners and allow local branching bounds.

[Random representatives](projections/NOMINATION_DEPTH.md) save a logarithmic factor in the group charge for binary matroids with zero uncovered mass.

[Nomination tails](projections/NOMINATION_TAIL.md) skip long collision paths by dropping representatives and charge the remaining rank to fractional group overlap.

[Propagation of collisions](projections/COLLISION_WAVE.md) bounds the cost of joint projections by repeated nominations and the spread to hidden groups by their total overlap per round.

[Projecting the gaps](packets/GAP_PROJECTION.md) certifies incoming winners and charges the remaining uncertainty to repeated nominations.

[Gap capacity](packets/GAP_CAPACITY.md) bounds the number of incoming keys by contraction ranks and reduces the block term under a local rank condition.

[Sampling whole keys](packets/KEY_DONORS.md) reduces the error term for one-sided overlapping cutoffs to O(e H^(1+η)) by protecting donors across repeated labels.

[Adaptive delays](packets/ADAPTIVE_DELAY.md) let the first two answers guide extra comparisons, paying for the choice with a second sample.

[Paired delays](packets/PAIRED_DELAY.md) pay for unresolved keys by disagreement on one shared sample and improve the exponent for imperfect one-sided cutoffs.

[Downset replay](packets/DOWNSET_REPLAY.md) removes the reverse cutoff family by recursing on fewer keys while keeping the original matroid and order promise.

[Shared donors](packets/BLOCK_REPLAY.md) give exact optimisation with different overlapping cutoff families for winners and losers under arbitrary prior comparisons.

[Stratified replay](packets/STRATA_REPLAY.md) removes the colouring assumption for exact optimisation from one imperfect packet preparation under arbitrary prior comparisons.

[Replaying imperfect packet decisions](packets/PACKET_REPLAY.md) gives exact optimisation from one preparation, charging additive error while keeping every retired label in the matroid.

[Fixed forecasts](repair/CLONE_FORECAST.md) can leave almost every label unresolved even with adaptive global cuts and collateral pivot certificates on a connected nested matroid.

[Private forecasts](repair/PRIVATE_FORECAST.md) let every label choose a different successful proposal, with logarithmic comparison cost in the list size for bounded pivot depth.

[Coloured thresholds](lower-bounds/COLOUR_THRESHOLDS.md) detect all certificates of any fixed length in expected O(n log log(4+n)) comparisons.

[Pair thresholds](lower-bounds/PAIR_PILOTS.md) take expected O(n log log(4+n)) comparisons for arbitrary graphs, giving the same bound for two-comparison certificate detection.

[Local price windows](repair/WINDOW_CUT.md) give exact repair at a different scale for each label, with a sharp formula for the effect of retiring correct decisions.

[Bucket dots](prediction/BUCKET_DOTS.md) subtract exchanges spanning a whole bucket from the repair cost and count the probes supplied by boundaries.

[Stopping auxiliary repair early](prediction/TAIL_VOTES.md) gives linear comparison duels when most true anchor prefixes have bounded directed cut value.

[A directed cut](prediction/DUEL_CUT.md) gives linear comparison duels for small maximum cuts or large median cuts. Greedy joint extensions expose the paired case.

[Three-edge shortcuts](rivals/THREE_HOP.md) charge repeated batches of rival comparisons only for missing corners of three-edge paths split by the mask.

[Pairing after sorting disjoint lists](rivals/RIVAL_ENVELOPE.md) transfers unrestricted transport bounds to perfect matchings avoiding known comparisons, including O(√k) loss on k arbitrary chains.

[Permanent splits](rivals/IDEAL_SPLIT.md) give perfect opposite-shore pairings using only unknown comparisons with O(log³(2d)) loss on all ideals of any matroid.

[Freezing the cover](rivals/CORE_RIVALS.md) improves the cost of partial pairing after comparisons to O(√log(2d) · m/(d−m+1)), with √k in place of √log(2d) for k chains of ideals.

[Log prices](rivals/LOG_PRICES.md) give the sharp Θ(√k) loss for perfect pairings across k chains and a block predictor with the same dependence on k.

[Partial pairing](rivals/PARTIAL_FOREST.md) keeps only unknown comparisons and covers half the disagreements at constant loss for a fixed number of laminar families, even for masks that violate the known order.

[Two orders](rivals/TWO_FLAGS.md) need at most one fixed comparison per rank under a front promise. Without exchange or comparison constraints, pairing costs factor one on two chains and [constant loss](rivals/CONE_PRICES.md) on any fixed number of chains.

[Joining signature cells](rivals/SIGNATURE_JOIN.md) gives constant loss for two partitions after dropping direct exchange feasibility. The formerly hard binary grids have an exact 3d−1 comparison algorithm.

[Perfect exchange matchings on forests](rivals/FOREST_RIVALS.md) cost factor one for one laminar family and Θ(d^(1−1/k)) for k families. Even two partitions can force a square-root loss at either exchange basis.

[Perfect pairings along a chain](rivals/CHAIN_RIVALS.md) attain factor one on arbitrary matroids. Fixing the exchange basis gives a weighted assignment bound and a test for missing comparisons.

[Sharing the rank cost](repair/JOINT_GUARDS.md) transfers simultaneous mistake bounds to weaker comparisons. Pay for missing predecessors when needed and refund the remaining rank gap.

[Global and local windows](repair/GUARD_WINDOWS.md) removes the choice of two bases from the cutoff bound and learns overlapping local tests with hindsight prefix lengths.

[Maximal overlap](projections/MAX_OVERLAP.md) still encodes arbitrary optimisation in both orientations. [Bracketing the cutoff](projections/CUT_WINDOW.md) prices the active window by its width and two endpoint deficits.

[Stable partners](projections/STABLE_PARTNERS.md) learns one pairing for every interleaving of two bases from the old order alone. Mean complementary overlap estimates worst-order pairing error within a constant factor.

[Capped count correction](batches/COUNT_CAPS.md) recovers every projection in low-overlap partitions without predicting the assignment. The comparison bound charges squared count errors per request even with arbitrary multiplicities.

[Intersecting cut reports](projections/POOL_CUTS.md) discovers tree-compatible prefix splits on arbitrary two-basis inputs. The duplicate count in the retained pools bounds the cost of recombining noisy cuts.

[Collision partitions](projections/COLLISION_PARTITION.md) tolerate repeated nominations inside unknown bounded groups even after hidden deletions. Merge predicted overlaps locally and repair once.

[Coarse graph correction](batches/COARSE_GRAPH.md) keeps every wrong guess plus at most ε(n+w) expected extra edges in O(n/ε) expected comparisons on a simple graph, without knowing the hit count w.

[Pooled thresholds](certificates/THRESHOLD_POOL.md) remove the log-log overhead for hidden blockers. Two phases suffice on arbitrary eligibility, with n bounded-rank requests, bounded clean load and n/P hidden blockers and exceptions.

[Protected prefixes](batches/SAFE_PREFIXES.md) construct sparse supersets for every small deletion and arbitrary additional contraction in a batch of matroids. This gives automatic cutoffs for collision sampling with polylogarithmic blocker counts.

[Screening edges](batches/EDGE_SCREEN.md) keeps a sparse superset of wrong guesses in expected linear comparisons even with a fixed power of log P hits per key on average. A thinned pivot cover handles arbitrary hits at hidden vertices.

[Cached union pilots](certificates/CACHE_UNION.md) give linear comparisons for a linear number of bounded-load requests with O(n√P/log(2P)) incidences or shared blocks. Only blocks containing a winning representative need opening.

[Revalidation](certificates/REVALIDATE.md) reaches linear comparisons for n/P^δ unresolved rows for any fixed δ > 0 at the full blocker scale. For n rows the overhead drops to O(1 + log log(4P)).

[Sampling both sides](certificates/DOUBLE_SAMPLE.md) filters arbitrary row matroids against a common hidden deletion. At most n/√P unresolved bounded-rank rows suffice for linear comparisons at the n/P error scale, with bounded clean load and unrestricted eligibility.

[Collision lists](certificates/COLLISION_LISTS.md) charge each blocker once for bounded clean load. Compressing identical eligibility patterns reaches n/P blockers in linear comparisons when patterns shrink with the active rows.

[Hidden slot competitors](certificates/HIDDEN_SLOTS.md) allow unequal shortlists and a shared unknown blocker set. Following collisions improves the unit-list bound.

[Middle copies](prediction/MIDDLE_COPIES.md) classify two-unit presentations with matroid support and show how both easy support passes can leave any matroid.

[Cheapest claimants](prediction/SLOT_PRICES.md) certify a fraction of the rank in Rado presentations and overcome the cycle obstruction to home votes.

[Restricted reassignment](prediction/REGION_SLOTS.md) extends local votes to expanding slot lists. Two cycles can reverse nearly every vote with one minority label.

[Local exchanges](prediction/REGION_EXCHANGES.md) bound the error of regional votes even at high connectivity. Dispersed rank summands give expected O(n + Pk) comparisons with k minority labels.

[Sampling local votes](prediction/REGION_VOTES.md) decodes nearly unanimous regions using fractional rows with different weights per occurrence. All common order-statistic sweeps together can leave exponentially many optima.

[Hidden regions](prediction/CUT_REGIONS.md) recover an unbounded partition up to O(n/d) vertices, then solve one sparse assignment across it. A second decoder amplifies regional votes in arbitrary matroids.

[Screening sparse cuts](prediction/CUT_ATOMS.md) replaces the logarithmic degree threshold by the repair factor P under small-set expansion. Two samples and a count of cycles leave a constant menu of predictions.

[Copying membership](prediction/COPY_CUT.md) gives linear comparisons if the improving graph has high nonzero degrees and only O(n) edges across the hidden winner cut. The decoder corrects sources before copying their bits.

[Slot shortlists](certificates/SLOT_LISTS.md) combine two-ended trimming with component rank losses for any reference basis. Linear total matched positions and small loss give O(n log₂(2+log* n)) expected comparisons.

[Disjoint switches](lower-bounds/DISJOINT_SWITCHES.md) force Ω(n log n) static comparison candidates while allowing adaptive discovery in O(log log n) expected comparisons. [Two shortlists](certificates/SWITCH_LISTS.md) lose at most one winner per missing assignment edge.

[Unit quotas on two links](repair/QUOTA_FRAME.md) give a frame correction even for nonrepresentable rows. Rank-one projections are exactly gammoids, already with mixed unit pairs and singletons.

[Splitting rows into stars](repair/STAR_SPLIT.md) turns a shared quota into a laminar correction. Projection preserves basis brackets, eliminating the repeated hidden cost for incidence forests with O(m) hidden coordinates.

[Two quota corrections](repair/QUOTA_CORNERS.md) extend minority-sensitive row optimisation to shared hidden coordinates. The rank of the two corrections together is at most the total distance to the nearer quota endpoints.

[Retiring unanimous keys](repair/RETIRE_VOTES.md) removes the double logarithm for arbitrary row frequencies. Exact recovery takes O(m + √(mk)) ordinary volume and extra comparisons, where k counts minority occurrences.

[Irregular frequencies](repair/IRREGULAR_VOTE.md) admit O(m + √(mk)) solver volume and O(m log log(4+m) + √(mk)) extra comparisons. [Repeated voting alone](lower-bounds/IRREGULAR_BIAS.md) can lose a logarithmic factor even on rank-one rows.

[Five adaptive passes](repair/ROW_VOTE.md) reduce expected row errors to 31 times the minority mass k. Retaining the row decomposition through repair gives O(m + √(mk)) solver volume and extra comparisons.

[Strict-majority circuit tests](lower-bounds/CIRCUIT_SUFFIX.md) can take quadratic solver volume even with adaptive dualisation. A single matching solves the same binary inputs at the half threshold.

[Switching direction](repair/BINARY_MARGIN.md) allows arbitrary alternating contractions and deletions with error at most 4k at a one-third cap. At a tie one error can travel an entire path.

[Adaptive binary tests](repair/BINARY_TESTS.md) certify losers from circuit deficits. Three guards turn the fixed-call obstruction into a strict expected overhead even for adaptive calls on disjoint copies.

[All-or-nothing keys](repair/BINARY_ROWS.md) give an adaptive one-occurrence-per-key algorithm for agreeing rows, robust to noise. Exact rescaling can require every copy, and an arbitrary fixed one-ticket decoder can fail on 45 keys.

[Half-size minors](lower-bounds/MINOR_HALF.md) lose a constant fraction of accuracy even with arbitrary decoding under uniform orders. A change of presentation allows simple pair sampling on exactly the same grouped rank.

[Rigidity of flat prices](lower-bounds/FLAT_RIGIDITY.md) forces a full-rank rounding direction even after arbitrary further lattice lifts of the standard flat prices. Changing the presentation can cut the error to one.

[Coupling two walks](repair/TIGHT_WALK.md) bounds the expected projected error of independent rounding by the rank of tight constraints. This removes the binary-term assumption on arbitrary finite lattices for each fixed order.

[Colouring lattice chains](repair/LATTICE_COLOUR.md) gives sharp VC dimension 2h−1 at height h for first exits. Binary submodular terms admit simultaneous halving on arbitrary lattices, with a grouped cyclic-flat application.

[Counting hidden chain jumps](repair/CHAIN_PROJECTION.md) gives simultaneous approximate halving with arbitrarily many price levels. For bounded-rank terms and boundedly many chains the error is O(m + √(mR)) at total rank R.

[Extreme extensions](repair/EXTREME_EXTENSION.md) embed every grouped rank in an indecomposable one using two banks of free labels and a single quota. The comparison target and vanishing-error halving both reduce to extreme rays.

[Parity drift](lower-bounds/PARITY_DRIFT.md) forces a constant error fraction when correcting one rounded rank by arbitrary submodular terms. Selecting edge terms separately gives vanishing error on the same inputs.

[Rounding on the cyclic-flat lattice](repair/FLAT_SCALE.md) allows arbitrary hidden prices at bounded height and handles groups split by flats. [Recombining quota rows](repair/REGROUP_CAPS.md) gives simultaneous unit error on the high-rank example that defeats every fixed subcollection.

[Approximate halving](repair/HALF_COUNTS.md) separates ordinary proxy preparation from a comparison-free rounding problem on dense inputs. One percent total error would give a power saving. [Uniform halving](repair/UNIFORM_HALF.md) gives a fixed choice on bounded-rank sums and a high-rank separation from fresh sampling.

[Refining two rounded ranks](repair/RANK_LADDER.md) gives logarithmic-depth deterministic compression for weighted quota trees and projected sums. [Aggregate rounding loss](lower-bounds/AGGREGATE_GRID.md) forces polynomial overhead on bipartite edge coverage even with hidden bits, and separately bounds signed errors on a common input distribution.

[Checking rounded squares](repair/GRID_RANK.md) gives a two-call reduction for repeated keys. [A star](lower-bounds/STAR_GRID.md) rules out uniformly accurate integral gradients, even with modular offsets. On complete bipartite graphs the obstruction survives optimising the scale and summing individual error budgets.

[Coordinate price widths](repair/WEIGHTED_BRACKETS.md) remove the visible volume term from the energy and allow prices narrower than one integer unit.

[Two hidden price bounds](repair/PRICE_BRACKETS.md) extend the square-root ordinary volume reduction to capacitated unions of arbitrary matroids. The proof samples overlapping submodular terms and repairs nonnested count intervals.

[Expanding count bands](repair/COUNT_BANDS.md) removes the logarithmic loss in ordinary solver volume for dense batches. Two repair levels per expansion suffice with a second-moment bound.

[A constant window on distinct keys](boundaries/KEY_WINDOW.md) suffices if the preparation also works on tied instances with a small power saving per label. This gives an equivalence for the stronger repeated-key problem.

[Wire costs for hidden shifts](lower-bounds/NETWORK_SHIFT.md) rule out fixed linear-size networks at every depth and force quadratic backward records. The depth trade-off is sharp on the translation promise.

[Public networks for feasible exchanges](ideals/RUN_NETWORK.md) give linear expected comparisons for fixed-depth, linear-size union circuits describing quota sets. The last shared vertex gives a comparison certificate even when the active paths are hidden.

[Length bands](ideals/RUN_BANDS.md) replace the log* term inside the ordered-quota comparison bound by a slower diagonal function. Each endpoint pays at most twice per band level.

[Batching quota comparisons](ideals/RUN_BATCH.md) gives linear expected comparisons for linear total changes on a fixed-depth tree. With only linear total runs the factor per label is now O(log(2+log* n)).

[Run counts bound packing depth](ideals/RUN_PACKING.md). This gives exact linear expected comparisons for every fixed run bound and even for bounded p-th moment with any fixed p > 1.

[Shared cutoffs for nearby quotas](ideals/INTERVAL_PRICES.md) replace a charge per row by local solves on changing labels. Bounded runs per label allow repeated reduction to problems of size L(n)².

[Correcting the sampled objective](projections/PILOT_CORRECTION.md) charges variation along one chain. A single unit covers all conflicts on star quotas, while four crossing quotas force linear cost for this certificate.

[Sampling on cyclic flats](projections/LATTICE_PILOT.md) replaces a common saturating basis by a choice per label. The comparison bound charges height and the number of labels that resist both sampling directions.

[Sampling jobs and private slots](projections/SLOT_PILOT.md) removes the need for an order-dependent forecast when one basis fills every cyclic flat. Arbitrary minors retain the comparison bound at the original height.

[Changing the sampling probabilities in the proof](projections/PILOT_TILT.md) puts the chain height inside the square root. This gives a sharp pilot error bound and removes a factor of t from the forced demand comparison cost.

[Minimum-cost walks](projections/LAYER_WALK.md) give an exact formula for missed sample copies and a comparison bound adding local charges over arbitrarily long flags.

[Cyclic-flat chains](projections/CYCLIC_PILOT.md) bound both pilot errors without uniform filling. A first moment for neutral votes suffices after intersecting independent samples.

[Open research questions](../RESEARCH_AGENDA.md) collect the decision criteria, alternatives and proof backlog. [Middle cuts](projections/MIDDLE_CUTS.md) records where the sampling proof stops and the distinct error budgets of the two pilots.

[Small rank constraints](projections/LOCAL_OVERLOAD.md) contribute at most a high power of the sampling rate under local nullity bounds. This gives rank conditions for the two large-slice tests.

[Label-specific forecasts](projections/WEIGHTED_GAP.md) allow arbitrarily oscillating hidden quotas with small total discrepancy. The same decoder handles nonuniform slices under two sampling tests and a small-slice decision tree bound.

[Arbitrary quotas and sizes](projections/QUOTA_GRID.md) remove the common denominator from the two-rate algorithm. The expected bound is O(n + F¹²⁰⁰ h) for the original sorted-sample defect h.

[Two sampling rates](projections/UNBOUNDED_UNIFORM.md) remove the block size bound for hidden uniform selections with quota fractions on a fixed grid. The linear regime tolerates n/F²⁰⁰ total defects.

[Hidden block rank functions](projections/BLOCK_ATOMS.md) extend the linear regime to arbitrary bounded blocks with strict local density and out-of-order labels.

[Two releases](projections/PAIR_ATOMS.md) give expected linear comparisons with hidden pivotal pairs and up to n/(F⁶ log²(2F)) exceptions, for F of order (1+log* n) log²(2+log* n).

[Pruning open wedges](projections/PAIR_PRUNING.md) gives an expected O(n log(2+log* n)) rate with hidden pivotal pairs and up to n/(1+log* n)⁵ exceptions asymptotically.

[Random colours](projections/COLOUR_PAIRS.md) recover short partner lists without sorting and improve the comparison rate for near-perfect pivotal pairings.

[Partial answers from hidden blocks](prediction/FACE_SCREEN.md) bound the total easy mass on hard priors, even with an arbitrarily hard remainder.

[Hidden local solvers](prediction/FLAG_TRANSFER.md) recover arbitrary expanding minors approximately via median counts. A hard prior must put little mass on orders with cheap descriptions.

[A sorted sample](prediction/FLAG_SAMPLE.md) allows hidden blocks of varying sizes and nondecreasing quota fractions. A total defect of n^(1−ε) suffices for exact expected linear comparisons.

[Hidden uniform blocks with outliers](prediction/UNIFORM_SWEEP.md) allow arbitrary common block size and charge imperfect slices by the worst error of selection.

[Two candidate partners per label](prediction/PIVOT_CHAINS.md) give a deterministic one-round prediction when nearly all labels belong to hidden adjacent pivotal pairs.

[Local laminar helpers](prediction/AFFINE_HELPERS.md) have a sharp gain bound on the affine prior. Pairs attain it, and pooling the answers escapes it.

[Two witnesses for a lost winner](general/WITNESS_TRANSFER.md) transfer errors from approximate helpers and give a joint detection test for linear comparisons.

[Sampling a larger change cover](general/ANCHOR_COVER.md) removes the height term. Insisting on the original cover until a final batch can force sorting even for median selection.

[Covering signed changes](general/CHANGE_COVER.md) reduces two greedy runs to comparisons within a cover of size m and at most 2m final comparisons to outside labels.

[Adaptive scans and rank partitions](lower-bounds/SCAN_ROUNDS.md) can require Ω(n log⁽ᴿ⁾ n) charge in R rounds, even when one extra round of ordinary comparisons suffices at linear cost on the promise.

[Choosing scans in advance](general/SCAN_ADVICE.md) can cost Ω(n log n) in the component bound. On binary translation switches the information threshold for linear charge is sharp.

[Scanning the difference](general/CHANGE_SCAN.md) recovers all membership changes without either basis, paying only for swaps that fail to cancel.

[Changing the packet basis](general/PACKET_DATES.md) can encode Ω(n log₂ H) bits in the splits alone on simple graphs. A joint code pays only for the mask changes beyond linear cost.

[Omitting swaps](projections/MERGE_BARRIER.md) can require sorting even when one proposal needs no movement. [Price buckets](projections/PRICE_BUCKETS.md) remove the graph-size charge for shared shortcuts with few distinct disabled prices.

[Sharing path shortcuts](projections/PATH_SHORTCUTS.md) minimises the common set of enabled swaps in linear comparisons even when learning the separate costs would require sorting.

[Correcting a whole menu](projections/EXCHANGE_SCREEN.md) gives an exact rank test for freezing every label untouched by a failed prediction.

[One shortest augmentation](projections/AUGMENT_MERGE.md) handles a one-unit proposal in one parallel batch. [Finding the first k wrong predictions](batches/FIRST_ERRORS.md) skips arbitrarily long runs of confirmations.

[Following a walk of proposals](projections/MERGE_WALK.md) bounds all actual changes and the total scan cost on any one compatible order by the walk length. Confirmations remain uncharged.

[Merge before lifting](projections/VIRTUAL_MERGE.md) can reduce q comparisons to one. Clamping a running count on a single worst order gives the exact relaxed preparation distance.

[Distance to a dominating basis](projections/MERGE_DISTANCE.md) equals the worst separate distance over compatible orders. A single change after a merge can force a full rank of new comparisons even for spanning trees.

[A static catalogue obstruction](projections/STATIC_CATALOGUE.md) forces linear preparation for every proper restriction-closed class in the prefix rank test, even allowing subexponential menus.

[Merge two bases](projections/PRICE_MERGE.md) in one comparison per disagreement on one side, retaining the better count at every threshold. Different easy matroids can cover different prefixes.

[One spare pair or two passes](projections/QUARTER_REPLAY.md) lets directed rounding reach the exact optimum. Any unpaired label can be the next endpoint. Finding its partner cheaply remains open.

[Directed rounding](projections/DIRECTED_ROUNDING.md) preserves every Hall certificate and rounds every surviving prefix in the favourable direction. [A dual layering](projections/TRANSFER_LAYERS.md) prices movement already available from comparisons.

[One spare place](projections/PAIR_SLACK.md) makes the hard-instance promises compatible with a staircase defeating all reversible proposals from the half basis for both flow scores.

[Paired comparisons and weighted Hall cuts](projections/FACE_FLOW.md) give a path formula for the guaranteed movement score and an asymmetric alternative to counting bad sample labels.

[Small imperfect samples](projections/FACE_SURPLUS.md) would suffice for general linear comparisons. A closed prediction certifies a contraction and deletion.

[Adaptive full anchor queries](ideals/ANCHOR_GAME.md) have exactly the deterministic prediction power of asking membership bits of a hidden basis.

[One comparison per outsider](ideals/ANCHOR_RADIUS.md) attains the exact minimax error even against predictors given all slots among sorted anchors.

[Predicting a chain of greedy answers](exchanges/FLAG_RADIUS.md) has an exact minimax error computed from ranks. Independent shortest paths fit auxiliary shuffles to desired scores.

[Guessing levels](exchanges/SCORE_LAYERS.md) allows even infeasible guesses and costs at most two membership errors per unit of total displacement.

[One partition for every interleaving](exchanges/STABLE_CELLS.md) splits overlapping temporary batches into independent minors and checks all proposed batches in expected linear additional comparisons.

[Even deciding coverage](projections/STABLE_BARRIER.md) by small stable batches can cost a sort on a graph with a known optimum. Extra batch capacity helps on this example.

[Sorting both projection unions](projections/SMALL_STABLE.md) finds every stable batch of at most t pivots in deterministic O(n + w log(w+1)) comparisons for actual combined union size w.

[A geometric tail](projections/NOMINEE_TAIL.md) allows choosing the worst group order after seeing the entire sample when matching against final deadlines.

[A matching of intervening winners](projections/NOMINEE_DRIFT.md) is forced when a batch produces few distinct nominees. Its expected shortfall costs at most two per group.

[Adaptive probes](projections/PACKET_PROBE.md) — A test for universal linear comparisons asks whether two unread sample coins can knock out one tenth of projected winners.

[Matrix translations](lower-bounds/MATRIX_ROUNDS.md) keep almost n bits hidden through (1−o(1)) log₂ log₂ n rounds of linear work. One extra round recovers the whole basis on these orders.

[Hidden groups with nearly one bit per label](lower-bounds/SHELL_ROUNDS.md) rule out even exponentially large menus of peelable splits in few rounds. One more round recovers the entire answer.

[Trimming a split after the first sample](prediction/TRIM_SPLIT.md) extends the shared threshold test to approximate proposals by guessing a low-corank flat.

[Rematching incomplete certificates](prediction/LAST_LABEL.md) saves one power of the sampling probability when testing a menu with a tight split.

[Peeling short circuits](prediction/PEEL_SAMPLE.md) uses the same structural parameter to test a split and to solve its local problems. Dense fundamental circuits can hide short collective witnesses.

A [tail bound for overlapping certificates](prediction/PRIVATE_COINS.md) lets one sample screen splits with arbitrarily large components. Each long fundamental certificate costs at most one exception.

[Sampling both sides of a split](prediction/SPLIT_SAMPLE.md) screens many proposals using a single sorted sample, switching between two counts of the same deficit.

[Hidden batches of winners](lower-bounds/PREFIX_ROUNDS.md) force doubly logarithmic rounds even to approach a basis filling a fraction of price prefixes. The example admits a matching adaptive algorithm.

[Shared cells](prediction/SHARED_CELLS.md) give a symmetric rank formula that charges a reversed pair once across arbitrarily many layout boundaries.

[Layouts with prefix deficits](prediction/GRID_DEFECT.md) allow every interior prefix to miss rank and let the analysis skip runs of costly grid cells.

[Two orders and a hidden partition](prediction/HIDDEN_GRID.md) give a two-draw decision criterion when long gaps in one order have small total basis diameter.

[Choosing one basis in hindsight](prediction/OFFLINE_SURVIVAL.md) allows all logarithmically many hypothetical orders to be seen together, with an information bound for varying the basis.

[Common bases for several hidden orders](prediction/FACE_SURVIVAL.md) give a decision test via the survival probability of an adaptive sequence of price splits.

[Record highs](projections/PROFILE_RECORDS.md) characterise distinct nominations after a hidden release and give a test using the number of bases lost in a price split.

[Hidden changes of rank](projections/LEAF_PROXY.md) allow different exceptions per price interval and charge a shared matrix error once per leaf.

[One prescribed extension per target](projections/CIRCUIT_SPONSOR.md) permits any fixed number of extra rows and covers short circuits behind a hidden contraction.

[Two releases per name](projections/DOUBLE_PIVOT.md) charge only the overlap of two spanning sets and handle hidden pairs with shared errors.

[Structural row nominations](projections/PIVOT_CUT.md) use an unweighted greedy completion. A rank cut bounds losses without a supplied matching.

[Sampling proposed winners](projections/TARGET_SPONSOR.md) screens menus whose sampled labels can each activate two rows and revoke earlier suggestions.

[Independent depth limits](projections/BATCH_CAPS.md) remove the growing loss factor. For arbitrary matroids we can screen menus by O(n/log n) actual outsider wins in expected linear comparisons.

[Reusing samples across retries](projections/BATCH_STACK.md) handles recursive approximate children locally and isolates interference from discarded calls.

[Replaying cheaper contractions](projections/BATCH_DIRECTION.md) handles losers in two exact trials and separates information about a selected label from the whole output.

[Replaying a contraction](projections/BATCH_REPLAY.md) isolates the information reaching a future trial and separates it from the information in the full batch.

[Bounding the information in old batches](projections/BATCH_MEMORY.md) removes another logarithm from the menu loss factor for arbitrary matroids.

[Delayed winners](projections/BATCH_DELAY.md) separate the weighted counts of all and never-sampled winners within one binary call.

[Reinserting a missed label](projections/BATCH_INSERTION.md) charges failures to winners one level down and isolates a sufficient moment bound on retry indices.

[Compressing the failures](projections/BATCH_COMPRESSION.md) preserves the guaranteed decrease and improves the loss factor under a local winner condition.

[Contracting whole batches](projections/BATCH_REBUILD.md) handles unbounded local winner counts and improves the general menu loss allowance to order n/(log n · log log log n).

[Rebuilding a prefix](projections/PREFIX_REBUILD.md) permits any fixed number of local outsider wins per group, even with unrestricted row overlap and no winning gap predictions.

[Discounted records](projections/RECORD_SCAN.md) remove the merge colour and multiplicity restrictions by letting each class change its representative repeatedly.

[First successful thresholds](projections/FIRST_HIT.md) learn merge colours in a few passes and give a sharp single-scan bound on a sparse binary example.

[Variance on a public table](prediction/ROW_VARIANCE.md) compares the amount learned about the basis with the chance of naming the hidden row.

[Representatives inside dense flats](projections/CLASS_SCALE.md) guesses a merge-tree colour to replace a winning outsider without finding the cheapest label.

[Learning only the new directions](projections/GAP_FLAGS.md) uses the rank profile after contracting guessed winners and charges for inversions between gaps.

[Learning gaps in parallel](projections/DATE_REPLAY.md) pays a rank increment per date during training and only the actual losses after replay.

[Guessing winning gaps](projections/RELEASE_GAPS.md) learns many competitor directions at once and handles different local deadlines in a common scan.

[Two-pass obstruction](projections/RELEASE_WINDOW.md) shows how two losses can cost arbitrarily many charges and uniform scans can waste nearly the entire sample.

[Ordered release tests](projections/ORDERED_RELEASE.md) learn a different pool of competitors for each candidate and can reuse any subset in the next pass.

[Screening projected ranks](projections/RELEASE_SCREEN.md) chooses among many reference bases and hidden row sets before solving one release.

[Learning a hidden flat](certificates/FLAT_MENU.md) allows a linear number of paid deletions generated in O(n/log n) steps in a public closure system.

[A short adaptive sequence](certificates/RANK_PILOT.md) of O(n/log n) set extrema costs expected linear comparisons and lets menu tests bound rank instead of counting competitors.

[The bounded comparison game](certificates/PAID_MENU.md) characterises both outcomes and permits hindsight choices among local certificates.

[A shared matching estimate](certificates/FLOW_SCREEN.md) tests exponentially many plans at once when large matchings can spread across competing pairs.

[Five bases](prediction/WIDE_CAP.md) turn arbitrarily small positive expected gain into a linear margin on every successful run by counting expensive comparison endpoints.

[Changing the contraction price](prediction/POWER_SURPLUS.md) makes the rank threshold arbitrarily close to the current rank fraction and rewards variance across children.

[Paid trees](prediction/PAID_TREES.md) turn overlapping span witnesses into distinct projected losses and give a comparison budget test for a negative answer.

[The surplus game](prediction/SURPLUS_GAME.md) charges a contraction by twice its rank minus its size and accepts arbitrarily small positive gains.

[Flat prefixes and strict balance](prediction/FLAT_GAME.md) hold simultaneously in the winner-only test by switching strategies when the promise looks doubtful.

[The winner-only test](prediction/STRICT_GAME.md) reduces the report game to strictly balanced minors without preparatory comparisons.

[Edge sampling](certificates/EDGE_SAMPLE.md) finds a sparse remainder with a vanishing deletion budget and removes partition advice under a fragmentation hypothesis.

[Fresh training](layouts/FRESH_BLOCKS.md) proves a linear bound under the release range hypothesis, including the dyadic layout test without a representation.

[The split game](prediction/SPLIT_GAME.md) characterises linearity using ordered partitions with a minimum block size.

[A discount for small problems](prediction/CAP_RECORD.md) forces simultaneous expansion and limits the pieces exposed by adaptive comparisons.

[Four public bases](prediction/FOUR_REFERENCES.md) suffice for the general report game by decoupling predictions from contractions.

[Essential comparisons](exchanges/CELL_STARS.md) verify a proposed
answer in expected O(m) comparisons for an m-key exchange cover.
For early and late orders the verifier uses only cover keys.

[Direct exchanges](exchanges/DIRECT_EXCHANGE.md) show that every changed
winner has an oppositely changed neighbour. Membership bits on
any exchange cover determine the entire optimal basis.

[Forecast flips](exchanges/SHORE_FLIPS.md) reduce each direction after one
projection to at most 2m adaptive maximum searches. The same total
query bound holds across selective batches.

[Selective deadlines](exchanges/SHORE_VARIATION.md) give total prediction error
at most 2m across all updates in one direction. Forcing all labels
with the same prerequisite set can instead cost Ω(m^{3/2}) in error.

[Adaptive deadlines](exchanges/SHORE_ROUNDS.md) target at most 2m labels per pass.
A long run requires a chain of simultaneous winners with strictly
increasing prerequisite sets.

[Shared deadlines](exchanges/SHORE_ANCHORS.md) let one maximum serve
many outside prerequisite edges. The number of required searches
can be independent of both height and outside size.

[Disjoint maximum tests](exchanges/SHORE_MAXIMA.md) replace a solve
per outer layer by at most m nontrivial maxima on each side. The
height cost is now additive.

[Peeling layers](exchanges/SHORE_LAYERS.md) handles bounded-height
outer sets when no outer label sits between core labels. One gate can
hide quadratically many decisions from a single slack projection.

[One slack projection](exchanges/PROJECTED_SHORE.md) removes the set
extrema term when the cover also meets every Hasse edge. It leaves
at most 2m uncertain labels outside the m-key cover.

[Two extreme orders](exchanges/FREE_SHORE.md) leave at most m uncertain
labels outside an m-key possible-exchange cover. The two solves together
use only comparisons inside the cover.

[A free sorted chain](batches/FREE_CHAIN.md) removes any known chain
from both the key count and the legal drop bound, including during
recursive repair. Only keys outside it pay for comparisons.

[Only legal drops matter](batches/IDEAL_DROPS.md) extends the greedy
increment bound to submodular functions defined only on ideals. Frozen
keys can be removed without increasing the legal drop bound.

[Three recursive calls](batches/TENT_REPAIR.md) reduce the extra factor in
sparse packet repair to a power of log L by shrinking the final caps.

[Witnesses on several chains](exchanges/CHAIN_BARS.md) restore linear loss
when one surviving graph is a matching and cross-component exchanges
at the other basis are certified through a bounded number of sorted lists.

[Crossing rectangles](exchanges/CROSSING_PAIRS.md) disprove linear robust
matching loss. Removing k labels can destroy Ω(k log k / log log k)
pairs even with two optimal bases and two surviving perfect matchings.

[Two perfect matchings with no common edge](exchanges/RECTANGLE_PAIRS.md)
lose nearly 5k/2 pairs after removing k labels in binary matroids.
This is sharp for a recursive family of rectangle layouts.

[Routing through promoted pairs](exchanges/PROMOTION_PATHS.md) forces
path covers on every subset where two surviving matchings disagree,
with simultaneous disjoint routes at each price threshold.

[Sparse packet repair](batches/SPARSE_PACKETS.md) gives expected linear
comparisons for bounded marginal drops if at most n/(1+log* n)^(1+ε)
coordinates are wrong on each compatible order, for any fixed ε > 0.
The errors may have arbitrary sizes and signs.

[One repair for the whole tree](batches/SIGNED_JUMPS.md) improves the
bound for submodular greedy increments to O(n H log₂(2HD) log₂(2D))
expected comparisons. For bounded marginal drop counts D this matches
the ordinary matroid rate, with H = 1 + log* n.

[Exact merging by marginal drops](batches/DROP_MERGE.md) uses two
extreme solutions to locate the keys affected by a crossing cover.
This gives O(n H log₂²(2HD)) expected comparisons for arbitrary
submodular greedy increments, H = 1 + log* n, D the maximum drop
count along a chain, rounded up to at least one.

[Square-root repair](repair/ROOT_REPAIR.md) gives the ordinary rate
for batches of total rank O(n) on n keys. [Combined passes](repair/HYBRID_PASSES.md)
improve the second logarithm of [packet rates](packets/PACKET_RATE.md)
from log₂(2H+k/n) to log₂(2+k/n) for count error k, H = 1 + log* n.

**[Counting future splits](general/FUTURE_TREES.md)** gives deterministic
prediction and exact expected O(n H log₂(2H)) comparisons on every
matroid, H = 1 + log* n. A single pass prices each split by how
many continuation trees it leaves. Lean verifies the core accounting.
The complete algorithm has a written proof.

[Browse by topic](README.md) · [Research status](../STATUS.md) · [Project home](../README.md)

[The exact filtering law](sampling/FILTER_LAW.md) gives the entire distribution
of Karger rejection counts from the rank-size table, even conditional
on sample rank and size. A uniform basis needs no recursive solve.

[Variation of simplification nullity](projections/CLASS_VARIATION.md) counts
exactly the misses of the two-outsider test and gives a linear
solver when a hidden layout permits one independent crossing.

[Learning which groups compete](layouts/RIVAL_DRAIN.md) finds an order with
few disjoint improving exchanges across each boundary when one exists.
It allows separate unordered drains or exact local solvers.

[A random level](lower-bounds/LEVEL_REPLAY.md) can force Ω(n log* n) comparisons
to learn an order for fresh tests with hindsight matchings.
[Count-based optimisation](packets/SHUFFLE_COUNTS.md) solves every matroid
on that hierarchy in expected linear comparisons, even for arbitrary
sibling permutations.

[Sharing a seed across groups](rivals/BATCH_SEEDS.md) gives the sharp
tradeoff Θ(n + p² + np/t) for prediction with p clone groups and
at most t possible batches. The upper bound extends to hidden
classes of ordered exchanges.

[Random pairing versus fixed batches](rivals/CLONE_BATCH.md) gives sharp
one-round prediction bounds for p groups of interchangeable labels.
Random comparisons cost Θ(n + p²) in the worst case and a fixed
comparison graph costs Θ(np).

[Choosing rivals after sampling](trees/TREE_REPLAY.md) gives a constant
number of adaptive tester runs for certain random tree distributions.
The matching can change with the sample. The general case remains open.

[Merging competing packets](rivals/PACKET_RIVALS.md) uses sampled
contractions to discover small groups, with an O(d³) approximation
to the best maximum connectivity of unions of groups of size at most d.

[Recursive rival discovery](rivals/RIVAL_RECURSION.md) allows fresh
linear-cost tester runs on ordinary inputs if repeated priorities
save a logarithmic factor raised to any fixed power greater than one.
Geometrically shrinking comparison batches suffice for the cost bound.

[Sampling adaptive trees](trees/ADAPTIVE_TREES.md) lets a tester spend
comparisons to discover rivals. A predictor uses O(log(2 + log* n))
tester runs and O(n) further expected comparisons at fixed accuracy
and width. Finding a universally effective tester remains open.

[Routing through gap prices](trees/TREE_SLOTS.md) characterises exactly
which comparisons a tree can cover. Testing its cuts independently
can lose a logarithmic factor even on a matching.

[Testing disagreements on trees](trees/TREE_PACKING.md) gives a single
posterior coupling on arbitrary matroids that hides inversions from
every fixed tree, even with extra true comparisons chosen in hindsight.

[Shared representatives](trees/SHARED_REPS.md) give exact expected
O(n log₂(2+kK)) comparisons for fractional exchange-edge covers
of width k and total weighted tree size Kn. This removes both the
log of log-star and the need for a per-label load bound.

[Hidden translations](rivals/RIVAL_SHIFTS.md) force large load for fixed trees.

[Competition under random contractions](rivals/RIVALS.md) recovers the
bins of a nested quota system and their order up to reversal.
Relative partner scores suffice even when absolute scores are small.

[Simultaneous packs](trees/SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](trees/NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

[Recycling pair losers](rivals/HOLD_BIN.md) always produces a basis in at
most r comparisons. A connected example slips below half overlap.
Small circuits reveal useful groups even through a global quota.

[Random pair votes](rivals/PAIR_VOTE.md) measure the area under the
prefix-rank excess. Projection converts any weak vote into a
random feasible basis. Greedy completion can slip below half.

[Charging failed tests](lower-bounds/TRACE_ERASURE.md) allows adaptive rows
under a hidden common deletion and measures overlap on the visits
actually made.

[A common hidden deletion](lower-bounds/COMMON_ERASURE.md) can have linear size
when the proofs use target-specific chains and blocks of linear total
length. Different guesses of the deletion can be combined.

[Posterior peeling](prediction/POSTERIOR_PEEL.md) allows a common deletion of
unlikely winners before counting hidden exceptions. Two supplied
bases suffice even when the prediction can choose either polarity.

[Hidden deletions](lower-bounds/HIDDEN_PEEL.md) let even losers count towards the
short-proof target. Each label may have its own unknown bounded set
of blockers. Repeated searches recover progress despite shared blockers.

[One-sided short proofs after any transcript](lower-bounds/MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

[Conditional decisions without sorting](packets/VIRTUAL_PACKETS.md) use
predecessor packets and an exact minimum-rank helper test.
[Repeated keys](packets/PACKET_RATE.md) allow arbitrary multiplicity with
cost depending on rank per key or count error per key.

[Sorted set maxima](boundaries/ORDERED_MAXIMA.md) cost expected O(m log₂(2+k))
comparisons on m keys for induced matching size k. This weakens the
crossing condition for delayed matroid solves.

[Delaying local solves](boundaries/RANGE_BILL.md) charges the general comparison
rate at each merge to the winner-count range lost there. This gives
an expected bound for laminar repair sensitive to local problem sizes.

[Repair after branching quotas](heaps/LAMINAR_MERGE.md) costs deterministic
O(n log₂(2+k)) comparisons for relaxed nullity k. Overlapping
prerequisites incur an additional rank term inside the logarithm.

[Two orders after nested selection](boundaries/NESTED_SCAN.md) give the exact
winner-count ranges along a scan. Bounded relaxed nullity suffices
for deterministic linear comparisons, and the local test can pass
even with linearly many wrong labels.

[Selection on uniform slices](layouts/UNIFORM_FLAGS.md) allows hidden
blocks of arbitrary rank. An unweighted search chooses the public
blocks, which may differ from the hidden ones.

[Hidden group sizes](layouts/FLAG_LOADS.md) replace a single density with
one number per rank. Bounded deviations from decreasing group
sizes suffice for exact expected linear comparisons.

[Covering losers](layouts/LOSER_COVER.md) gives exact expected linear
comparisons when all but a bounded number of labels belong to
reciprocal pairs. The algorithm need not know those pairs.

[Reciprocal prices](prices/RECIPROCAL_PRICES.md) group losers using two
multiplicity vectors. Cheap prices on a hidden constant fraction
suffice for exact optimisation if the condition persists on minors.

[Hidden predecessor sets](packets/PACKET_MENU.md) permit noisy unions of
packets. Repeated latest exchange partners give a concrete sufficient
condition even when the partner lies outside the local block.

[True-input windows](boundaries/TRUE_WINDOW.md) weaken the sufficient preparation
target to a constant error fraction on the actual order. Many
incomparable predecessors can protect a single exchange.

[Marked frontiers](boundaries/FRONT_EXACT.md) compute the exact worst independent
batch gain by a longest path, with a factor-four alternative that
stores only the prefix set.

[A prefix rank test](boundaries/FRONT_CUT.md) only needs cut bits on competitors
available together. It gives a linear programme for bounding independent
batch gains and a four-chain example separating the tests.

[Predicting cut bits](boundaries/CUT_DECODING.md) bounds the gain of every
independent batch by twice the mean count range of a random union
of colour classes of the possible-exchange graph.

[Sharing the boundary](boundaries/SHARED_BOUNDARY.md) forces Ω(N log N)
comparisons on N labels for a single bit about conditional regional
answers, even when ordinary optimisation takes linear comparisons.

[A sharp range obstruction](packets/VIRTUAL_SORTING.md) forces Ω(m log R)
comparisons for even one conditional bit in a region of m labels
with winner-count range R. The full instance has Θ(mR) labels.

[Conditional decisions](packets/VIRTUAL_RANGE.md) use two virtual scans to
certify membership inside a region. Nested boundary constraints and
bounded internal components give deterministic linear comparisons
in the region size alone.

[Pretending the separator is sorted](packets/VIRTUAL_SPLIT.md) gives
ordinary smaller problems with no new comparisons. Each discarded
label or hidden order exception costs at most one missed winner.

[Sorting a separator](exchanges/SWAP_SHORE.md) splits the possible-exchange
graph without comparing across the cut. Summable separator costs
give deterministic linear comparisons. Hitting every triple that
can change an exchange partner leaves a matching.

[Deterministic prediction for repeated keys](cuts/GROUP_PORTAL.md)
uses O(m H log₂(2H) log₂(2HV/m)) comparisons for any fixed
fraction of errors on V occurrences of m keys, H = 1 + log* m.
The proof combines changing bases with packing splits.

[Recovering trigger order](general/PORTAL_FLOOD.md) improves the bound at
packing depth h to O(n H log₂²(2H)) for H = 1+h. Prediction is
deterministic. Exact optimisation uses randomised repair.

[Contracting a prediction after deleting exceptions](adaptive-tests/THIN_RESTRICTION.md)
preserves every rejection. Across rank fractions from 1/4 to 1/2,
a fixed gain over random overlap with this certificate would suffice
for linear comparisons.

[Disjoint routes](adaptive-tests/SPLIT_ROUTES.md) locate the missing winners in a
known network. A matching prediction costs at most the sum of local
rank deficiencies in missed winners.

[Four rows in binary matroids](projections/XOR_FOUR.md) need additional searches
only where distinct prefix classes split simultaneously. Two ways
to price those searches give an instance-sensitive exact algorithm.

[Estimating win counts](projections/COLOUR_COUNTS.md) makes three-row certificates
affordable without identifying their exact union. A positive density
of such certificates or other cheap decisions would suffice for linear
expected comparisons.

[Arrival scores](projections/ARRIVAL_SCORES.md) give exact splits from a spanning
forest of any reference basis. One marked label suffices to encode
general optimisation if the least safe scores are required.

[Local scores](ideals/PARALLEL_SCORES.md) give many simultaneous tight cuts.
A parallel-pair inequality suffices and a matching charges mistakes
once across all score levels.

[Guess a comparison and split](ideals/PARALLEL_SPLIT.md) gives two ordinary
minors even when the guess is wrong. A local parallel-pair test
characterises all auxiliary matroids giving such splits.

[Direct-sum minor stability](ideals/SUMMAND_DISTANCE.md) shows that rank
error of range d costs at most 2d whole summands, sharply.
[Essential ideals](ideals/ESSENTIAL_IDEALS.md) give the largest set of
quota implications preserving all possible greedy answers.

[Sampling demand on hidden lists](adaptive-tests/LAYER_DEMAND.md) allows asymmetric
eligibility among winners inside tight layers. It applies to
overlapping quota sets even when the lists are unknown.

[Trimming sampled packets](packets/TRIM_PACKET.md) removes the block size
bound when predecessor and successor sets within hidden blocks
have small primal and dual ranks respectively.
The false predictions are charged to a single contraction per side.

[Refreshing the screen](batches/REFRESH_SCREEN.md) gives n L^(1/2+o(1))
expected comparisons under inverse logarithmic switch decay at
one scale. Only the original pointers need to survive into minors.

[Screening intervals](batches/INTERVAL_SCREEN.md) handles hidden wide brackets
and gives o(n L) expected comparisons when normalised switch counts
vanish at the single scale 2^L, with L the general comparison factor.

[Short paths in improving exchanges](batches/BANDWIDTH.md) give an exact
log-star rate in the hidden bandwidth of the improving graph.
The same note reduces two pointers to one with hidden exceptions.

[Unsorted packet thresholds](packets/PACKET_THRESHOLD.md) test all extreme
rules against a sparse sample in expected linear comparisons and
give nearby pointers under inverse logarithmic switch decay.

[Counting expensive subsequences](prices/SWING_BANDS.md) gives exact
expected linear comparisons when local switch densities decay as
an inverse power greater than one of the logarithm of block size.

[Random search budgets](prices/SWING_BUDGET.md) let us pay the general
comparison rate only for hidden exceptions. Even a hidden positive
fraction with small local switches suffices for a recursive reduction.

[Insert only on failure](prices/SWING_INSERT.md) gives exact expected linear
additional comparisons on any transcript with bounded simultaneous
switches. More generally the log-star rate can use the switch size.

[Sorted lists](prices/CHAIN_TIERS.md) reduce the exact comparison rate from
log* n times logarithmic factors to the same function of the number
of lists. Even a hidden correct cover costs its description just once.

[Closing at a deadline](prices/EXPIRY.md) gives a deterministic linear-comparison
split into ordinary minors sharing a slot per block, with at most εn
prediction errors for fixed ε. It uses the hidden exchange graph.

[Weighting ranks in hindsight](prices/PRIORITY_RADIUS.md) forces bracket
shrinkage even counting just the endpoints of a matching selected
after the comparisons. The exceptional set can depend on the matching.

[Refining both endpoints](prices/FOREST_RADIUS.md) puts a common slot in
every radius-r ball of a public graph in O(n r log₂(2r(1+log* n)))
comparisons at fixed accuracy, with geometric growth along walks.

[One forest for truthful lists](prices/FOREST_LISTS.md) gives a sharp menu
bound for exchange matchings and deterministic preparation in
O(n log₂(2+log* n)) comparisons for fixed accuracy. Outside a small
exceptional set, every unresolved exchange has strictly nested brackets.

[Noisy binary matrices](adaptive-tests/MINOR_RECTANGLE.md) admit a selection and repair
bound on every minor. Large minors can still require the whole original
sparse description, even after allowing arbitrary auxiliary coordinates.

[A neighbourhood of poor references](pivots/REFERENCE_BALL.md) can hide an
arbitrary matroid. Moving a sublinear distance cannot give a linear
majority margin with a sparse remaining exchange graph.

[Two trees encode sparse binary matrices](certificates/TREE_EMBEDDING.md). With
arbitrary orders the tree problem is equivalent to charging linear
comparisons for a single XOR circuit of unrestricted depth.

[The third clock](certificates/THIRD_CLOCK.md) gives an additive majority margin
of exp(−d/2) per row of improving degree d. A binary tree construction
forces exponential loss for this margin in both orientations.

[Choosing a reference basis](certificates/CAPACITY_MENU.md) from exp(O(n/log n))
candidates costs expected linear comparisons. We pay for each outsider
with more than two improving exchanges at the best basis, plus εn.

[Deletion to a sparse graph class](certificates/SPARSE_DELETION.md) gives
a+b+√(ab)+εn expected deletions when a rows and b columns suffice.
It allows different components to use different solvers.

[Leave two improving exchanges per outsider](certificates/STAR_DELETION.md).
A linear-comparison search finds a reduction to two spanning forests
with expected deletion cost at most 3a+b+εn when removing a rows
and b outsiders would suffice.

[Testing a survivor proposal](sampling/SAMPLED_PARTNERS.md) uses a constant
number of unweighted sample bases. One list of masks works for all
proposed sets and orders with small empirical errors.

[Arbitrarily many partners](sampling/MANY_PARTNERS.md). Contraction lets us
match almost all disagreements between stable filters even after
deleting any linear number of edges. No rank deficit assumption is needed.

[Four exchange partners](sampling/FOUR_PARTNERS.md). When two price orders
have stable random-half filters with small rank deficit, their
disagreements admit four nearly complete inversion matchings with
no edge reuse.

[Forecasting whole bucket addresses](pivots/REVERSE_FORECAST.md) removes
the logarithmic penalty on each interval's random-half deficit.
A backwards count gives a deterministic sorting bound and an
expected comparison bound for stopping at unordered buckets.

[A fresh half of the survivors](sampling/FILTER_RESIDUAL.md) is almost a
basis when sampling stalls. A certificate algorithm just on balanced
instances with small random rank deficit would lower the paid threshold
below 3/4.

[Extra contraction rank](boundaries/SHIELD_MARGIN.md) measures exactly the
majority margin for series pairs and the longest known chain for
graphic pair requests.

[Adaptive contraction](boundaries/ADAPTIVE_SHIELD.md) closes the common price gap
with O(u log(2+h)) comparisons on the u unmarked keys for at most h
marked wins. [Series pairs](boundaries/SHIELD_REDUCTION.md) encode arbitrary basis
optimisation in this task even when all unmarked labels always win.

[How much can a prefix count move?](layouts/RELEASE_RANGE.md)
Two releases attain the entire range. A hierarchy with widely spaced
levels gives linear expected comparisons under any fixed power tail
on these ranges, with no need to learn them first.

[Fewest low-depth pieces](layouts/SEAM_REPAIR.md).
Find the minimum number t of cuts in expected linear comparisons
at fixed depth. Residual area R bounds missed winners by √(t R),
even if most original gaps exceed the depth budget.

[Merging through a few bad gaps](layouts/GAP_MERGE.md).
Linear expected comparisons if at most n^(1−ε) layout gaps exceed
a fixed deficit, with no bound on the peak. With linear area the
exception allowance improves to n/(1+log* n)^ε.

[All prefix bases at bounded deficit](layouts/DEPTH_SCAN.md).
Every fixed maximum layout deficit gives linear expected comparisons.
The same simulator handles adaptive maximum queries whose replies
draw arcs of bounded overlap.

[One outstanding loss per gap](layouts/RETIRE_CUT.md).
Recognise layouts with maximum deficit one and compute every prefix
basis on them in expected linear comparisons, with one final audit.

[Distance travelled in a public layout](layouts/LAYOUT_SLACK.md).
Bounded average rank deficit across the gaps gives expected
O(n (1 + J(n))) comparisons, where J iterates log-star itself.
The layout can predict every membership bit incorrectly.

[Sharing prices across contractions](adaptive-tests/ATOM_SLICES.md).
Many disjoint slices of a surrogate can share a single sampling
and error budget, even when cuts split visible blocks.

[What a sample can see](adaptive-tests/ATOM_WINDOWS.md).
Disjoint windows bound prediction error. Even approximate ranks
and free comparisons touching the sample face a round lower bound.

[When exact hidden prices are expensive](adaptive-tests/ATOM_BARRIER.md).
Exchange witnesses force disjoint contributions on random binary
matroids, simultaneously over all bases and small-block partitions.
One uniform surrogate escapes the obstruction.

[Sample the constraints too](adaptive-tests/ATOM_PILOT.md).
For capacitated paths, charge the square root of vertex throughput.
The same proof handles distinct matroid constraints on shared resources.

[Two drops can still need almost every copy](batches/SLOPE_GAP.md).
Weighted selection separates short codes from small auxiliary
matroids. [Aligned transfers](batches/TWO_DROPS.md) suffice for two copies.

[Count the drops, forget the prices](batches/DROP_CODE.md).
A joint greedy answer needs one bounded counter per key outside
a known chain. Prediction can tolerate arbitrarily many copies
when the number of marginal drops stays small.

[Distinguish counts without fitting their values](batches/COUNT_COVER.md).
A nested test characterises exactly what one auxiliary greedy answer
determines. The heavy-key family has a linear-size helper.

[One heavy key forces quadratic signed cost](batches/HEAVY_KEY.md).
Even a constant-error fit with capped coefficients can be expensive
on a fixed grouping. Selection solves the examples in linear comparisons.

[Compress repeated keys using signed ranks](batches/SIGNED_SKETCH.md).
A fractional fit of greedy counts can pay for a small recursive
solver. A dual test asks for correlation with one ordinary matroid.

[Pay less when projections keep choosing the same winners](batches/UNION_CHARGE.md).
With total rank at most n, a sublinear union lets us recover the
whole table with linear overhead and sublinear recursive input.

[Pay for overlapping projections by total rank](batches/ROW_SKETCH.md).
Sample whole matroids to forecast counts and repair on symmetric copies.
This lets many references share the cost of finding certified winners.

[Prepaying a few demands to merge pilot choices](batches/CONTEXT_HEIGHT.md).
Bound the cost by overlap along a single path, with an exact limit
for independent binary choices.

[One report survives every allowed deletion](batches/DELETION_SPAN.md).
Two spans serve many pilots with separate exceptions. A random
restriction in the proof bounds the cost of protecting all choices.

[Pay for a common set of demands once](batches/SHARED_PILOT.md).
A short list of approximate pilots tolerates unknown omissions while
keeping local costs small across every block.

[Choosing a different sample in every block](batches/LOCAL_ANCHOR.md).
Batch overlapping blocks and colours in two spans, then optimise
globally over unions of affordable pieces.

[One sample gives every extension of a cover](batches/ROW_ANCHOR.md).
Two comparison spans let us optimise over every superset of a sample,
even with quadratically many fragmented slots.

[Dropping rows can unlock a whole subtree](batches/SLOT_MERGE.md).
Let the cover algorithm decide which rows to drop to merge slots.

[Learning shared suspects without forecasting them](batches/HYBRID_CHARGES.md).
Use a single scan for public slots and choose local trees adaptively.

[Choosing the tree after the comparisons](batches/ADAPTIVE_CHARGES.md).
Compete with every retained subset and hierarchy, paying for forecast
errors only at the dearest retained row of each public type.

[A tree of charges for arbitrary suspect lists](batches/TREE_CHARGES.md).
Different row scans share one allowance per eligible subtree.
[Grouped pivot descent](batches/GROUPED_PIVOT.md) handles all the copies
in expected linear comparisons, even with quadratically many slots.

[Only later centres can force a payment](certificates/SLIDING_SWEEP.md).
Nested rank squares let us ignore some cheaper exchange partners
without losing distinctness of the remaining charges.

[Spending the singleton savings only once](certificates/SHARED_SWEEP.md).
A common modified order allows overlapping groups of predictions
to share one error allowance under a stronger partner test.

[A further error needs a fresh suspect](certificates/STAR_SWEEP.md).
A cutoff argument handles arbitrarily many singleton errors under
an ordering condition. Three batched searches suffice for the public test.

[Three errors need at least three suspects](certificates/TWO_SUSPECTS.md).
The matching conjecture holds for every Hall test with at most two
neighbours, including the case of two singleton rows and their union.

[One outsider cannot be the sole suspect twice](certificates/SELF_WITNESS.md).
Two minimum searches identify whole groups with at most one mistake.
A directed cycle is necessary for the general matching to fail.

[Keeping the witnesses together](certificates/MARKED_WITNESS.md) uses a shared
random sample and short lists. The first witness must be compatible
with the second, and each outsider pays at most once.

[Restricting the rank square](certificates/WITNESS_WINDOW.md) shrinks both
witness lists at the same comparison cost. One late column can
separate a zero score guarantee from a linear one.

[Choosing which predictions to keep](certificates/WITNESS_CUT.md) combines two
witness tests with a bipartite cover. On a binary family the joint
bound saves a linear number of rows where either test alone saves none.

[One matching covers every mistaken label](exchanges/EXCHANGE_SATURATION.md)
using reversed possible exchanges. Two maxima per outsider bound the
mistakes on a specified subset of the predicted basis.

[Three chains](exchanges/EXCHANGE_GRID.md) show why common winners matter.
With d missed winners only about 2√d disjoint possible exchanges
may join the two sets of disagreements. This is sharp for the
three-chain construction.

[Disjoint possible exchanges](exchanges/EXCHANGE_COVER.md) pay for each missed
winner. This lets a rank-slack prediction leave some pairs unresolved,
even when those pairs form a dense graph.

[Perfect pairings after comparisons](cuts/IDEAL_MATCHING.md) avoid all known
comparisons over real or complex representations if either shore may
supply both ends. A related prediction bound holds for all matroids.

[One distribution on pairs](rivals/UNIVERSAL_PAIRS.md) matches, for example, 99% of two
disjoint bases while charging every rank slack O(√log n). It also removes
the inverse-separation logarithm from the fractional prediction bound.

[One worst order](ideals/TIGHT_LIFT.md) measures the exact worst error after
grouping and splits repair into two disjoint low-rank calls and a final minor.

[Stopped mask prices](cuts/STOPPED_PRICES.md) give a sharp square-root
logarithmic cost per unit of average slack at constant pair separation.

[Making groups interchangeable](ideals/GROUP_PRICES.md) has an exact error
formula and costs at most two wrong bits per hidden price exception.

[Unordered prices](ideals/UNORDERED_PRICES.md) remove the cost of ordering
hidden cutoffs and allow arbitrary overlapping sets.

[Comparing price regions](ideals/PRICE_REGIONS.md) reduces the dependence on
the number of quota runs from linear to square root.

[A shared quota forecast](ideals/QUOTA_FORECAST.md) needs one comparison per
contraction after sampling and allows crossing constraints.

[Random contractions](ideals/RANDOM_SLOTS.md) reduce the general question to
predicting one bit per label with a small constant error rate.
[Identifying uncertain bits](ideals/CONTRACTION_COST.md) can cost a logarithmic
factor even on a uniform matroid.

[One test per outsider](ideals/SLOT_TRANSFER.md) transfers local prefix
bounds across a sorted subset, allowing several long chains and
arbitrary cross comparisons.

[Long sorted chains](ideals/SWING_CUT.md) of arbitrary lengths and number
admit exact expected linear comparisons at bounded switch size,
including a version with exceptional comparisons.

[Layered prefix repair](ideals/SWING_LAYERS.md) gives an exact linear
comparison bound on a single transcript of bounded height and
bounded simultaneous switches.

[Local costs of simultaneous switches](lower-bounds/SWING_COST.md) need only be
small on a positive fraction, with no global width assumption.

[Moving an antichain between two slots](lower-bounds/SWING.md) gives a sufficient
condition for linear comparisons. The order of all labels without
short proofs has a linear description when few can switch together.

[Arbitrary comparison transcripts](ideals/IDEAL_LIFT.md) admit an exact
minimax fit to any auxiliary matroid with just two extra selections.

[Fitting a path to a basis](structure/PORT_FIT.md) gives an exact minimax formula
for any matroid and ordered buckets. With the optimum supplied the
layout lower bound is tight for every error scale in the worst case.

[Approximate layouts can require sorting](structure/PORT_SORTING.md) even when
the true basis is fixed. This rules out a single high-accuracy one-bit
tree prediction after sublinear preliminary fixings on arbitrary matroids.

[Routing exchanges through tree edges](structure/PORT_CLOSURE.md) characterises
exactly when a linear-comparison tree relaxation preserves the optimum.

[Hidden block prices](ideals/PRICE_BLOCKS.md) give linear comparisons under a
separation condition at the actual optimum, allowing hidden exceptions.
A tree layout with bounded price count gives O(n log(2 + log* n)).

[A hidden layout](ideals/HIDDEN_LAYOUT.md) requires linear information even
on a graphic example. A small menu fails with exponentially high
probability under one distribution of prices.

[Paired width after comparisons](ideals/IDEAL_PAIRS.md) has an exact formula
on compatible orders, an obstruction to fixed layouts and a subadditive
bound for matroid unions.

[Localising the defect](ideals/IDEAL_CUTS.md) only charges pairs of ideals
whose differences lie on opposite shores of one tree cut. The global
defect may be linear, even in a single possible-exchange component.

[Solving between context changes](ideals/IDEAL_BLOCKS.md) gives deterministic
linear comparisons for arbitrary matroids given bounded ideal defect
and a comparison order of bounded cut width as defined there.

[Two possible prefixes](ideals/IDEAL_POLAR.md) give a sharp bound for
randomised prefix prediction. Constant pairwise rank defect can still
force logarithmic expected deficit, even in one graphic component.

[Small errors on possible prefixes](ideals/IDEAL_GAP.md) suffice for exact
repair. Lean constructs a single basis with uniformly bounded deficits
from any approximate nonnegative integer count on comparison ideals.

[Independent corrections](trees/GAP_COMPONENTS.md) separate any rank relaxation
into components. Only one needs solving, determined by the unordered
relaxed optimum. Lean checks the rank construction and greedy identity.

[Restore one family](heaps/SLOT_PIVOT.md) solves priced slots for arbitrarily
many mutually crossing nested chains in deterministic linear total time.

[Two crossing families](heaps/SLOT_PAIR.md) combine two priced-slot solvers
with linear extra work. In particular two mutually crossing nested
chains admit deterministic linear total time including assignment.

[Short paths can lose a logarithm](exchanges/LONG_DETOURS.md). With two true
optima on a binary matroid, imposing any fixed path length loses
Ω(k log k) extra pairs after k exceptions, even for a matching
against disjoint paths.

[One basis change restores missing exchanges](exchanges/PIVOT_CUBE.md).
Worst greedy disagreement bounds the loss in any ordered paired minor
additively. The changed labels route all restored pairs in the original
fundamental graph with explicit restrictions on their positions.

[Peeling outer windows](heaps/SLOT_LAYERS.md) gives deterministic linear
total work for priced unit slots at bounded strict containment depth,
including a full assignment. Short windows can nest more deeply.

[Unions with large, overlapping operands](adaptive-tests/UNION_ROUTES.md) admit
expected linear comparisons for arbitrary mixtures of paving, dual
paving and bounded-size matroids with linear total incidence. The
same holds for rank errors O(s/log₂²(2+s)) from uniform on s labels.

[Linear comparisons through sparse submodular tables](adaptive-tests/ROUTE_TIMES.md)
gives exact expected linear comparisons for O(n) bounded-arity,
bounded-width tables with unrestricted variable degrees. This includes
unions of arbitrary bounded-size matroids with O(n) total incidences.

[Delaying packs and replaying exchanges](structure/DELAY_PACKS.md) gives
deterministic O(n log₂(k+2)) comparisons when each layout edge
separates at most k pairs of any ordered paired minor. This includes
bounded split width and allows unbounded ordinary connectivity.

[Charging only improving exchanges](structure/PACK_THRESHOLDS.md) gives an
expected bound sensitive to the actual price order. It can be linear
even when every layout has paired width proportional to n.

[Certifying winners from a nearby exchange graph](structure/INTERFACE_CORNERS.md)
gives deterministic linear comparisons for arbitrary matroids within
bounded rank error of a bounded-interface submodular table tree.
The two optimal bases may be disjoint.

[Local free product errors](structure/FREE_MERGE.md) add across ordered splits.
Sublinear power bounds on balanced splits give expected linear
comparisons, including for typical random triangular binary matrices
on every weight order.

[Binary staircase approximation](structure/LINE_STAIRCASE.md) requires
rank error of order at least √n. At this scale even triangular
matrices with every transversal a basis capture arbitrary binary
matroid optimisation.

[A fixed staircase captures the general comparison problem](structure/STAIRCASE_RATE.md).
Additive rank error d reduces exact optimisation to the comparison
rate on d labels, independently of tree height. Even a slowly growing
allowance can encode arbitrary instances with essentially no loss in
the comparison rate.

[Rank approximation by shallow quota trees](interleavings/RANK_COLOURS.md)
controls worst-order greedy error on arbitrary matroids. Two
constructive rank tests per layer suffice to witness a large error.
A second proof allows overlapping prerequisites and dependent masks.

[Hindsight interval projections can fail](interleavings/INTERVAL_BARRIER.md)
even on highly connected binary matroids where one fallible partition
prediction suffices. Whole-block orders give an exact error formula.

[Compress overlapping projections](interleavings/PROJECTION_SPLIT.md) to one
solve. Linear average coverage on uniform orders by a fixed list
of linear total rank gives a worst-order partial prediction. A
hindsight version uses sparse independent assignments in slices.

[Local tests for a minimal counterexample](sampling/CRITICAL_CUT.md) force
expansion on every cheaper scale. A coarse selection algorithm can
exploit disjoint cheap lifts and dense restrictions even in intervals
chosen with hindsight.

[Comparison costs of connected witnesses](structure/CORE_PRODUCT.md) add
across cores. Failure of a uniform linear bound forces connected
examples with exponentially many equally sized minimal obstructions.
Their individual costs account for the whole optimum up to O(n).

[Keeping a prescribed direct sum connected](structure/CONNECTORS.md) costs at
most 2t−2 extra labels for t connected pieces. The bound is sharp
even for binary matroids. This gives a finite connected exclusion
test for the direct-sum reduction.

[Three unavoidable families](prices/LAMINAR_OBSTRUCTIONS.md) characterise
bounded binary packing height. Excluding one fan, one laminar matroid
and the dual of one laminar matroid suffices for exact expected linear
comparisons. The class may contain every nested staircase.

[Linear comparisons from excluding a fan and a staircase](prices/BINARY_PACKING.md).
A tree of connected direct-sum minors forces a long induced path
or a large half-graph. Together with packing depth this gives exact
expected linear comparisons under the two exclusions. For binary
matroids excluding a fan suffices.

[Shifting the matching](exchanges/SHIFTED_PAIRS.md) gives linear loss after
deletions in the disjoint-pair case on classes excluding one fan
and one staircase. It also bounds the height of ordered connected
partitions of a fundamental graph.

[Common prices on connected groups](prices/STABLE_CONTACTS.md) give
deterministic linear preparation on classes excluding one fan and
one staircase. Outside a small exceptional set every unresolved
exchange must nest. Lean checks the finite colouring theorem.

[Fans and staircases](prices/HALF_GRAPH.md) characterise the minor-closed
classes with bounded directed distance on matched exchanges. This
puts a constant bound on the size of a witness to incompatible
prices in these classes.

[Reading cap changes backwards](prices/CAP_WINDOWS.md) bypasses the
finite-plane example. On every matroid a large remaining matching
of nonnested contacts must support ordered branching trees with
strictly decreasing upper bounds.

[Reusing earlier upper bounds](prices/RECORD_CAPS.md) charges dense
graphs by triangular patterns around each target. A finite-plane
example forces many such charges for this decoder.

[Saving a rejected rank](prices/WIRE_FORECAST.md) extends chronological
forecasts to reachability networks of arbitrary depth. Every cut
wire pays once across all targets. Linear-size bounded-depth
networks give linear comparison preparation.

[Two marks per timed path](exchanges/MULTI_RESERVE.md) gives a sharp half
guarantee for disjoint marks. Keeping every path instead gives
independent layers with a geometric tail. Fully disjoint timed
paths can still carry rank at least the number of live tests.

[Reserve one vertex of each path](exchanges/TIMED_PATHS.md) respects the
individual scan windows and gives independent representatives.
The resulting rank bound ignores conflicts between strong components.
A binary example rules out full disjointness within the windows.

[Credit the other side of a Hall obstruction](exchanges/SCAN_CREDIT.md)
gives the minimum extra rank for a fixed scan. Six exceptions can
force linear rank in the earlier blocker lists while the revised
cost is zero. Large remaining costs require disjoint paths.

[Testing incompatible pairs in one scan](exchanges/CONFLICT_SCAN.md)
allows cycles. A shared set of blocking labels costs its marginal
rank once. Sampling columns handles bounded competition even
when each competing column is arbitrarily large.

[Rematching with partial orders](exchanges/DOT_REACH.md) changes the orders
for each Hall test. After k exceptions an acyclic graph of routes
between columns of height h gives at most (1+h)k lost pairs.
This also works with the unresolved edges of a transcript.

[Order windows for crossing dots](exchanges/DOT_WINDOW.md) bound matching
loss by counting possible departures and arrivals separately in
each column. Two exceptions can create quadratically many new
reversed exchanges while the bound certifies zero crossing dots.

[Where new exchanges can appear](exchanges/TWO_HOP.md) locates both
endpoints within two directed steps of a small set in the old
graphs. This gives linear matching loss for bounded full degrees
and bounded surviving component size on one side.

[Inserting matched labels into the scan](exchanges/INTERLEAVE.md) saves
linear rank over placing them at the ends. Two spanning tests give
the exact minimum charge. At zero cost only local disagreements
can lie on an obstructing cycle alongside exterior labels.

[Matching outside a smaller problem](exchanges/EXTERIOR.md) bounds the
remaining disagreement by placing matched labels on either side
of a scan. It removes the dense attachments at zero rank cost.

[Eight exceptions can force linearly many false pairs](exchanges/SLOT_BARRIER.md).
Even cheap recursive rank splits and a choice of either direction
cannot rescue exact avoidance. The example has a perfect matching.

[Two positions per label](exchanges/TWO_SLOTS.md) gives a matching bound
when the two orders agree on one shore. Choosing an order separately
for each obstruction helps, but a strongly connected binary example
defeats even that test.

[Count the other candidates too](exchanges/WINDOW_SAMPLE.md) gives a linear
matching loss in the rank charges of arbitrary split leaves. Dense
cross-column exchanges can cost one even with unbounded cover size.

[Reorder a surplus test](exchanges/SURPLUS_ORDER.md) bounds matching loss
by a feedback vertex set of three exchange graphs with precedence
constraints. Binary examples separate the bounds and exhibit cycles.

[Vary the candidates](exchanges/SURPLUS_TEST.md) bypasses an unbounded
contraction cost. In auxiliary rank one at most four further pairs
are lost if all Y precede the mark, regardless of dependency depth.

[Match the prefix and keep its surplus](exchanges/PREFIX_PIVOT.md) bypasses
long prerequisite chains at a rank cost for switching contractions.
In auxiliary rank one this gives loss at most four beyond the initial
reduction when the prefix switch preserves columns.

[Move the prerequisites of a mark first](exchanges/PARALLEL_SPAN.md) charges
the minimum basis weight of the auxiliary matroid for dependency
depths. A long chain can cost nothing once its rank is covered.

[Pay for a mark or restart there](exchanges/BATCH_SPAN.md) bounds matching
loss by a choice at each marked position. A loopless rank-one
auxiliary matroid now costs at most four additional pairs even
with arbitrarily many runs.

[Reordering across marks](exchanges/MARK_SPAN.md) uses a rank-at-most-k
matroid to decide which labels can move earlier. It can recover
almost every pair when restarting gives zero, but a rank-one
example defeats the new rule in both directions.

[Rematching between greedy disagreements](exchanges/RESTART.md) handles
arbitrary alternation when the average prefix imbalance at the
marked positions is bounded. A single mark can require changing
arbitrarily many partners.

[Testing entire rows in disjoint windows](exchanges/ROW_WINDOW.md) gives
linear matching loss for a bounded number of passes, with arbitrary
row sizes and a separate penalty for misplaced labels.

[Recomputing the optima](exchanges/REFIT.md) after deleting k labels leaves
at most 4k reversed-exchange components crossing the old partitions
across both graphs combined. This gives linear matching loss when
the recomputed components have bounded size.

[A single hole defeats cheap splitting](exchanges/DENSE_SPLIT.md) gives a rational
example where every cheap tree retains a large leaf with different
minors. Dense exchanges give a separate matching rule for such leaves.

[Splitting at a rank cost](exchanges/RANK_SPLIT.md) extends the strong component
argument to recursive cuts. A complete bipartite set of backward
exchanges can cost one unit, independent of its vertex cover.

[Strong components after deletion](exchanges/SEED_COMPONENTS.md) share a rank
budget of k after k exceptions. Matching loss is linear for bounded
component size and for simple directed cycles of arbitrary length.

[Joint seeds](exchanges/JOINT_SEEDS.md) give an exact test for the worst
disagreement of two greedy answers after any comparison transcript.
Lean verifies the hitting set and parallel closure characterisations.

[Making the last competitor lose](exchanges/LATE_SUPPORT.md) bounds every masked
test on arbitrary exchange graphs. When one reversed graph is a
matching, bounded average late competition gives linear matching loss.

[Restoring deleted labels](exchanges/RESTORE_TEST.md) lets us set matched pairs
aside without a common basis. For two surviving matchings, any large
loss requires many paths through bad pairs alone.

[Changing the common basis](exchanges/MIXED_TESTS.md) reduces a logarithmic
test-cover lower bound to three tests on a binary family. A general
pivot criterion gives linear matching loss under a path condition.

[Testing two minors at the same basis](exchanges/TRIANGULAR_TEST.md) gives linear
matching loss in the pair case at bounded average backwards degree.
Two such tests handle a binary family needing arbitrarily many
adjacent-swap orders. Lean verifies the rank bound.

[Adjacent swaps](exchanges/ADJACENT_BUDGET.md) give O(k) matching loss at
bounded precedence height in the disjoint-pair case. A binary family
with two genuine optima needs arbitrarily many common orders but
only one adjacent-swap test order.

[Broken dots form decreasing subsequences](exchanges/DOT_LAYERS.md).
Removing Z can disconnect at most λ(Z) pairs from any increasing
sequence of canonical dots across both graphs combined. Lean checks
the rank and connectivity argument.

[A binary interval construction](exchanges/INTERVAL_FACTOR.md) shows the
logarithm is necessary if one basis is only checked on the paired
edges. The crossing construction above handles two true optima.

[Charging broken pairs to ranks](exchanges/PAIR_BUDGET.md) bounds the loss
after k deletions by O(k log(1+k)) for arbitrary orders when one
surviving reversed graph has maximum degree one. The bound is
independent of the promotion height.

[Promoting batches](exchanges/BATCH_CELLS.md) gives a robust matching for
two arbitrary orders with loss at most 3kL after k deletions.
L is a dependency height bounded by the number of winner runs on
the disagreement set. Lean checks the coin argument.

[Robust disagreement matching](exchanges/ROBUST_CELLS.md) tolerates k deleted
vertices at a cost of at most 3k pairs when one order puts its basis
first. A shared random cut also handles arbitrary low-connectivity
partitions. Lean checks the sampling argument.

[One matching inside two exchange partitions](exchanges/DOT_CELLS.md) works
for **every matroid**. Each disagreement pair is connected by reversed
exchanges at both bases. The paths can differ. Lean proves this from
the rank axioms.

[Learning overlapping hidden partitions](adaptive-tests/ADAPTIVE_BALLS.md) gives
expected **linear comparisons** for sparse transversal presentations,
sparse directed linkage networks and [sparse unions of bounded-size
strongly base-orderable matroids](adaptive-tests/ADAPTIVE_BALLS.md#unions-with-strongly-base-orderable-operands),
even with exponential growth.
The proof uses symmetric exchanges and free structural computation.

[Choosing a proxy after comparisons](adaptive-tests/SIX_PROXIES.md) costs exactly
one comparison per Vámos block for zero error. The same choice
works with six hidden inputs inside a larger submodular minimum.

[Routing through submodular tables](adaptive-tests/LOCAL_TRANSPORT.md) extends the
sparse network bound to hidden variables and arbitrary local matroids.
Bounded-size union operands with O(n) incidences suffice, and slow
incidence growth gives linear comparisons.

[Padding repeated unions](adaptive-tests/UNION_OBSTRUCTION.md) cannot produce Vámos
even by minors when every multiplicity is at least three. Arbitrarily
high multiplicities give exactly the minors of transversal matroids.

[Scaling matroid unions](adaptive-tests/UNION_PILOT.md) gives expected O(n + P r/√d)
comparisons for the union of d copies of **any** matroid, with union
rank r, H = 1 + log* n and P = O(H log₂³(2H)). The bound also handles
mixtures, charging each winner according to its assigned type.

[Sampling whole blocks](adaptive-tests/BLOCK_PILOT.md) permits private competition
and an arbitrary shared submodular cost. It gives linear comparisons
with bounded blocks and O(n/(H³ log₂⁸(2H))) shared bits, H = 1 + log* n.
The repeated-key solver also handles polynomially many copies in H
at the same comparison rate per key as for a single occurrence.

[Scaling capacities on random samples](adaptive-tests/SCALED_PILOT.md) gives exact
optimisation in expected O(n + P Σ √f) comparisons for directed
networks, summing optimal path loads f on finite arcs only. Here
P = H log₂³(2H), H = 1 + log* n, up to constant factors. This gives
linear comparisons for n/P² job types with arbitrary eligibility.

[Greedy error under submodular minimisation](adaptive-tests/PROJECTED_VARIATION.md)
never increases when replacing a local table. This gives several
bits per cut with unrelated groupings on different edges, and an
exact comparison bound for unions of overlapping matroids.

[One bit across each cut](structure/SPLIT_WIDTH.md) charges the smaller of
the connectivity before and after a prefix, maximised over prefixes.
The charges add on a tree and give expected linear comparisons for
bounded width even when ordinary connectivity is unbounded.

[Changing resolution](trees/RESOLUTION.md) charges interactions by rank
loss at each scale. It gives expected linear comparisons under a
summability condition on arbitrary matroid partitions, or on job
window lengths, and a related bound for matrix approximations.

[Safe releases](projections/SAFE_RELEASE.md) preserve every prefix span after
deleting marked labels in a contraction. At prefix width two every
maximal safe release returns all obtainable winners. Independent
marks give doubly exponential decay of the live rank in this subproblem.

[Combining pair projections](projections/RELEASE_FOLD.md) makes the two-thirds
step repeatable. Each surviving winner needs at most a third as
many released rows at hidden prefix width two. One projection
can still realise the whole pair union at width three, and can
fail at four even on two binary bases.

[Small row releases](projections/RELEASE_WITNESS.md) certify two thirds of
the winners in one expected linear batch at hidden prefix width
two. An adaptive sampling inequality controls the release sizes
for arbitrary matroids.

[Joint error prices](certificates/JOINT_PRICE.md) give an exact local test on
arbitrary comparison orders. On two binary bases, even fractional
contractions can miss a linear prediction gain on every subset.

[A rank bound on late rejections](sampling/RANK_TAIL.md) makes the paired
reduction robust. Additive rank error e leaves at most 2h+84e
undecided labels after six small-error repairs.

[A symmetric rank table on pairs](sampling/PAIR_KERNEL.md) lets two selections
settle three quarters of the labels. The remaining quarter can carry
an arbitrary balanced matroid. Even on ordinary lifted pairs, choosing
the sample after comparisons can beat every fixed sampling law.

[Correlated filters](sampling/FILTER_COUPLING.md) separate the paid sample
from the rank analysis by coupling a different extension to each
label. Sampling pairs together gives a linear net gain on a family
where the ordinary independent filter loses at every rate.

[Single insertions](sampling/MASK_BOUNDARY.md) certify additional losers
whenever two independent filters disagree on many labels. At the
paid endpoint one solved sample predicts every fresh sample with
sublinear expected error.

[Shared padding](structure/SHARED_PADDING.md) transfers any prediction advantage
from two bases to arbitrary matroids with arbitrarily small loss, even
if almost every half is a basis. Together with [thinned repair](repair/THINNED_SQUARE.md),
a penalty of 64/5 per error suffices for partial guesses.

[Two sampling policies](sampling/TILT_PAIR.md) convert any fixed prediction
advantage on two-base matroids into a quadratic improvement in
certified progress. Repeated replay preserves bit decisions.

[Replaying experiments](sampling/MASK_REPLAY.md) removes the restriction on
seeing the sample. At the sampling endpoint it yields fixed two-base
instances resisting every linear-cost membership predictor with
positive constant advantage.

[Paying for exact calls](prediction/PAID_DENSITY.md) lowers the critical rank
fraction bound to 3/4 plus any fixed positive constant. At the
endpoint a random dual restriction has nearly fair winner marginals.

[Critical density](prediction/CRITICAL_DENSITY.md) gives a uniformly dense
hard sequence if linear optimisation fails. Even an auxiliary problem
whose winners almost all lift cannot gain a linear rank excess.

[Noisy majorities](sampling/NOISY_CORE.md) allow mistakes in a recursive
auxiliary problem. For restrictions the best expected score is
a distance to a transformed basis polytope at balanced rank.

[Nearly minimum covers](certificates/PIVOT_DESCENT.md) cost expected linear
comparisons for fixed accuracy. A reference basis whose improving
exchanges have maximum matching size bounded away from full rank
by a constant fraction now suffices for a majority step.

[Auxiliary matroids](pivots/IDEAL_CORE.md) can guarantee a majority even
when no contraction works in either direction. For ordered buckets
the best margin equals the minimum overlap of two possible optima.

[Majority in a contraction](certificates/MAJORITY_CORE.md) gives a sufficient
condition for expected linear comparisons. In the smaller orientation
find a list covering the projected winners with more winners than
surplus candidates by a linear margin.

[Sharing a cover across a tree](prediction/SWITCH_COVER.md) charges repeated
violations once per constant-sign run. A single ordinary cover
suffices for an arbitrary sequence of feasible unordered swaps
retired immediately after each batch.

[Stable pivot batches](exchanges/STABLE_PIVOTS.md) are exactly the ideals of
a dependency order. Two projections test them without pairing up
the endpoints. A two-step update also packs local and remaining
error intervals together into the old profile.

[Sparse binary layers](certificates/PROJECTION_LAYERS.md) limit the union of
small projections even when the release limit grows linearly
with n for each fixed degree parameter. The obstruction holds
in both polarities at a fixed reference.

**[Repair with repeated keys](general/KEY_SEAL.md)** now costs expected
O(n + k H log₂³(2H)) comparisons for n keys, total count error k
and H = 1 + log* n, even with unbounded multiplicities. [Changing the reference basis](general/KEY_FLOOD.md)
improves the sufficient batch-gain target to O(n/(H log₂²(2H)))
with no rectangle hypothesis.

[Independent mistakes](packets/PACKET_DISAGREEMENT.md) can all be switched
in one batch. Covering comparisons with rectangles and colouring
the remaining labels gives bounds both with and without packets.

[Releasing a basis in stages](prediction/REBASE.md) preserves free winners.
Freezing both sides can nearly double the number of mistakes even
on a graph, despite improving the weight.

[Unordered sample blocks](boundaries/BLOCK_CONFLICTS.md) replace the sorting
factor log n by log(2+p) for deterministic menu prediction, where p
measures triangular exchange patterns between candidates. Local
matroid ranks account for unresolved comparisons.

[Sorted sample conflicts](prediction/CHAIN_CONFLICTS.md) give deterministic
linear-comparison prediction to any fixed error fraction from
a list of exp(O(n/log n)) bases. Each disagreement on the sample
forces a distinct incompatible slot outside it.

[Adaptive selection](batches/BATCH_UPDATES.md) updates each surviving batch
by one rectangle of arcs. Sorting a sublinear set of anchors alone
leaves linear batch gain on connected simple cubic graphs.

[Before seeing the answers](batches/BATCH_INTERVALS.md), a fixed comparison
graph must hit certain interval overlap graphs to prevent large
batch gains. A linear nonadaptive budget fails even for the median,
and a binary family forces unboundedly many adaptive rounds.

[The batch graph](batches/BATCH_GRAPH.md) tests whether one independent
batch can take basis A to basis B. The Fano matroid separates
maximum batch gain from VC dimension, although sublinearity of
either implies sublinearity of both.

[Unsorted anchors](packets/UNSORTED_ANCHORS.md) reduce the sufficient
preparation target to expected O(n/log log n) new winners in any
one independent batch. Round each element to its latest sampled
predecessor and solve on repeated keys. The same bound on VC dimension
suffices. This improves the [sorted sample](boundaries/WITNESS_ANCHORS.md) criterion.

[Independent batches](batches/BATCH_DISTANCE.md) characterise the diameter
of compatible orders within a factor of two. With sparse anchors this
improves the comparison-height factor to O(log²(2n)) for O(n) extra
comparisons. A logarithmic obstruction remains for this technique.

[Random cut prices](boundaries/CUT_PRICES.md) improve the K² promotion bound
to K√m for m cuts, or O(K^(3/2) √log(2+K)) for any number of cuts.

[Fractional cuts](boundaries/RANGE_CUBE.md) predict the basis without taking
intersections. A cover of possible exchange pairs of range cost K
allows at most K² new winners when promoting one comparison level.

[Crossing cuts](boundaries/RANGE_UNION.md) of range one can have union and
intersection of range half the comparison height, even on a cycle
with parallel edges. A height-dependent upper bound matches in order.

[Winner count ranges](boundaries/CHAIN_RANGE.md) give a deterministic merge
bound. Once the unsettled labels in a region are comparable, their
number equals the range of possible winner counts in the region.

[Independent cuts at each merge](boundaries/DELAYED_BOUNDARY.md) turn a partial
order into a rank bound on the labels still undecided. The two sides
can use different cuts and forget the order of all fixed labels.

[Hidden cubes with true quotas](interleavings/RANK_CUBE.md) preserve the obstruction
even when given actual node ranks, a relaxed optimum and a public
partition into two bases. The relaxed answer can have sublinear nullity.

[Hidden hypercubes](interleavings/HIDDEN_CUBE.md) defeat even arbitrary random
interleavings chosen from a laminar prerequisite tree alone. This
restriction matters because the matroid itself can guide our choices.

[Random depth-first orders](interleavings/DEPTH_FIRST.md) estimate worst prediction
error on series-parallel orders within O(√h) at parallel depth h.
A hypercube example makes this sharp for every subtree orientation.

[Random whole-block orders](interleavings/BLOCK_ORDER.md) expose at least 1/e of
the worst prediction error over all interleavings, including for
disjoint chains of nested requests with unbounded source degree.

[A random rank query](interleavings/RECEIPT_CUT.md) estimates the maximum joint
promotions within a sharp factor four for disjoint groups, with a
degree-dependent extension to overlapping sources.

[Choosing trees](interleavings/TREE_PEEL.md) gives an exact compatibility test for
exchange requests across weight orders and a joint rank bound on how
many losers can win despite incomplete evidence.

[Local closure times](trees/LOCAL_TIMES.md) let a tree detect rejections
in an arbitrary matroid using nearly full sets. Earlier losers and
previously certified predecessors may contribute to the span.

[Trees with extra rank](trees/RANK_SLACK.md) give expected O(n log(2+k))
comparisons if each circuit fits in a tree node of rank at most k
above its own. The underlying comparison test uses distinct closure
times and can cover individual exchanges across several trees.

[Interval releases](trees/RANGE_RELEASE.md) handle arbitrary interval jobs
in expected O(n (1+log* n)) comparisons. [Uncrossing](trees/UNCROSS.md)
characterises one-sided noncrossing exchange matchings.

[Unions of prefixes](trees/PREFIX_UNIONS.md) give expected O(n log(2d))
comparisons when each node may impose arbitrary quotas combining
prefixes of d child lists, provided these describe a matroid.
This includes choosing minimum-cost slots for interval jobs when
a bounded number of slots meets every job window.

[Crossing prefix covers](trees/CROSSING_PREFIX.md) need only pay for
prefixes ending at rejections. A hidden quotient can absorb
shared rank deficits. A single fixed forest can fail on n/10
prefixes in expectation.

[Hidden spanning sets](trees/TREE_SPANS.md) give a local test for arbitrary
matroids and expected linear comparisons for bounded fractional load
of local circuit covers. Different trees may contribute different
parts of the same witness.

[Overlapping quota trees](trees/TREE_PRICES.md) give expected linear
comparisons whenever a fixed number of laminar systems together
describe matroid independence. Two trees already allow connected
examples needing exponentially many terms in a minimum of laminar
rank functions.

[Preserving selected circuits](trees/CIRCUIT_FOREST.md) reduces to
a component test. Minimal obstructions have unbounded length even
at rank three. [Tree schedules](heaps/QUOTA_FOREST.md) give the full
laminar approximation identity.

[Scheduling delayed jobs](heaps/QUOTA_SCHEDULE.md) exactly measures the
best total rank error of a nested relaxation. Deleting rows until
no delays help gives a prediction criterion for arbitrary priors.

[Gap-sensitive median repair](structure/GAP_HEIGHT.md) allows bounded rank
errors on every cyclic flat except a bounded number per chain.
A single algorithm adapts to the threshold.

[Crossing quotas with prefix witnesses](heaps/SPARSE_QUOTAS.md) give a
deterministic linear bound when the total smaller-side size is
linear. Rows can share a reference set. This combines overlapping
minor answers and lets the analysis choose witnesses in hindsight.

[One extra quota](structure/ONE_CAP.md) on the incoming basis after each
old contraction already encodes every matroid. With sixfold padding
even rank tests involving up to a third of either basis look uniform
in both orientations. The reduction also gives an exact converse
using one core optimum and two selections.

[Two forests with arbitrary predecessors](graphic/PREDECESSOR_FOREST.md)
give expected linear comparisons when each label is spanned by
known cheaper labels and at most two reference rows. The cheaper
labels may themselves be outsiders. Redundant rows give a list
of bounded size containing the full optimum.

[Two choices per nomination round](certificates/SECOND_CHOICE.md) reduce the
hard-prior loss from 36 per cheaper exchange to 71 per pair, with
an initial factor two. A [self-dual tree example](certificates/PROJECTION_TREE.md)
forces exponential loss for any fixed projection size in the
common suspension approach over the rationals.

[Reverse prices](prices/REVERSE_PRICES.md) combine weight separation
and induced exchange stars. On a hypothetical hard prior, removing
whole reverse runs and recomputing neighbourhoods must pack a
linear fraction of the labels with high probability, for every
fixed star size.

[Releasing a small core](repair/CORE_REPAIR.md) improves repeated-key
count repair to O(n + k H log₂²(2H) (1 + log₂ b)) expected
comparisons, where k is the total absolute count error,
H = 1 + log* n and b = ⌈log₂(2 + log₂(n+1))⌉. New outside winners
are charged once along a path of samples.

[Replacement orders](entropy/PILOT_ORDERS.md) only need to preserve pilot
answers and the bracket tests on their exchange partners. This
can reduce the shared information from superlinear to linear
on the same input distribution.

[Pairwise separation](entropy/ARROW_CUT.md) gives expected O(h(n+J))
comparisons when a hidden cut separates every uncompared pair with
probability at least 1/h on each order. J measures the information
shared by the two suborders given the cut. The cut can depend on the
order. The proof uses prediction with actual exchange partners and
one information budget for the entire repair tree.

**[Recover hidden blocks from earlier probes](general/FLOOD.md).** On
arbitrary matroids the expected comparison bound is now
O(n H log₂²(2H)), H = 1 + log* n. Each successful probe helps
decode the next pass. Only exceptions need extra edges in the
message. This is a written proof with partial Lean verification.

[One-pass decoding](general/ERASE_FLOOD.md) saves a factor log₂(2H)
under a bound on dependence between anchor replies. The decoder
can reconstruct the very replies where its forecasts failed.
Whether this helps on every input remains open.

**[Nominate or describe a smaller forest](general/DENSE_SEAL.md).** For
H = 1 + log* n the general expected comparison bound improves to
O(n H² log₂(2 + log₂ H) / log₂(2H)). The written proof uses
nominations when many vertices have low internal degree and a
compressed description of connected dominating sets otherwise.
Lean verification is partial.

**[General iterated-logarithm bound](general/SEAL.md).** A written proof
gives O(n (1 + log* n)²) expected comparisons on every order. Closing
components as outsiders arrive leaves logarithmic-size prediction
problems. A forest degree code hides which labels went together.
[Binary tree shapes](prices/PRICE_CHAIN.md#2-the-rank-bill-is-linear-even-for-adaptive-retention)
make prediction deterministic. The exact repair still uses randomness.
The same construction transfers expected linear bounds through
excluded direct sums without a line-length assumption. Lean
verification is partial.

**[Elementary general comparison bound](general/SPLIT_CODE.md).** One exchange
forest describes all levels of a binary search. A deterministic search
over possible transcripts gives O(n log log n) expected comparisons
for every matroid and input order, with randomness only in sampling
anchors. The enumeration can be exponential.
[Lean proves correctness and the expected comparison bound together](../LinearMatroid/SplitCorrect.lean)
for the executable `splitDirect`, with independent anchor sampling.
Run `lake env lean SplitDemo.lean` for small binary examples.

**[Excluding repeated circuits](prices/CIRCUIT_PRICES.md).** For any fixed
k and t, excluding t copies of a (k+1)-element circuit in direct
sum as a minor gives expected linear comparisons. We allow a range
of prices and handle exceptional exchanges by nomination. The
argument also gives a sufficient condition on a positive fraction
of the exchange neighbourhoods on general matroids.

**[Excluding independent parallel pairs](prices/PRICE_CHAIN.md).** For every
fixed t, excluding the direct sum of t parallel pairs as a minor
suffices for expected linear comparisons. More generally a menu of
exp(O(n)) dual price vectors suffices for constant-error prediction.
The algorithm builds a sorted chain and pays only for rank guesses
on the labels it retains. The proof is partly formalised in Lean.

**[One forest for many matroids](batches/JOINT_FOREST.md).** Any fixed
batch on the same n labels costs O(n log log n + h) expected
comparisons when h bits describe the joint output. This includes
arbitrary submodular greedy increments. Up to log n matroids fit
the same asymptotic budget as one.

**[Repairing counts](repair/COUNT_REPAIR.md).** Predict the number of wins
per key across a batch, even with repeated occurrences. Errors can
cancel across rows. Repair costs the linear term once plus a double
times a triple logarithm per unit of net error.

**[A matching lower bound for reporting all splits](lower-bounds/CUT_BARRIER.md).**
Even adaptive interval cuts down to size n^α for fixed 0 < α < 1
can force Ω(n log log n) comparisons on nested and outerplanar graphic
matroids. The optimum can be public and n/24 labels can be removed
individually for free.

**[Earlier general expected comparison bound](general/CHANNEL_RAMPS.md).** For every
matroid and input order the written argument gives an exact answer in
O(n log₂(2L)) expected comparisons, L = 1 + log₂ n. It uses
[noisy prefix observations](channels/CHANNEL_SPLIT.md) and [adaptive stopping paths](channels/STOPPED_PATHS.md).
Formal verification is partial. This and the [earlier square-root bound](channels/BATCH_VARIANCE.md)
allow expensive structural searches and give no efficient total time guarantee.

* **[Exchange forests and singleton coverage](entropy/CONTACT_FOREST.md)** —
  sample each label with constant probability. No pair needs to
  survive together, and each projection can have a different grouping.
  A minimum spanning forest of the exchange graph costs 4n bits.
* **[Hidden projections of adaptive transcripts](entropy/MASKED_TRANSCRIPT.md)**
  — recover only the requested answers seen by a mask, with earlier
  answers available. This permits copy layouts on random subsets.
* **[Monotone copy layouts](entropy/MONOTONE_SLOTS.md)** — linear expected
  comparisons for arbitrarily many copies of a shuffle with varying
  multiplicities and monotone occurrence rows. A short index prefix
  can settle many comparisons at once.
* **[Packet spans](packets/PACKET_SPAN.md)** — the interleaving cost can
  depend on average overlap alone. The proof bounds the closest
  external exchange per packet even with unrestricted layouts.
* **[Interleaved packets](packets/INTERLEAVED_PACKETS.md)** — hidden packets
  can overlap. If at most w others start during each packet, the
  baseline is O(n log(2+w)), with a joint internal deficit charge.
* **[Hidden shuffled packets](packets/HIDDEN_PACKETS.md)** — the two-level
  grouping can be hidden. The cost pays mutual information about the
  grouping plus the packet and internal entropy deficits. Terminal
  components need only local packet order.
* **[Shuffled packets and submodular greedy](packets/PACKET_GREEDY.md)** —
  linear expected comparisons for every matroid under independent
  uniform sibling shuffles in any known tree. The general submodular
  bound pays output entropy and input entropy deficit.
* **[Adaptive threshold requests](entropy/ADAPTIVE_SOURCES.md)** — repeat
  the certificate tests on the same frozen batch, requesting the
  source of each small-group threshold. This extends bounded sharing
  to hidden mixtures and projections using only one-key event bounds
  on boxes.
* **[Robustness to a change of law](entropy/READ_DIVERGENCE.md)** — a single
  solver for each reference Q costs O(n + KL(P ‖ Q)) in expectation
  under any order law P, for fixed sharing bound.
* **[Bounded sharing alone](entropy/READ_LIMIT.md)** — every matroid admits
  linear expected comparisons if each independent random input
  feeds at most a fixed number of keys. A key may read arbitrarily
  many inputs, even with singular pair distributions.
* **[Shared random inputs](entropy/READ_KEYS.md)** — linear expected
  comparisons on every matroid for bounded reuse of independent
  randomness and bounded pair densities. [Correlated rare moves](channels/RARE_TREE.md)
  force the full double logarithm for the stopped-path client and
  escape the product projection bound.
* **[Load variation](cuts/LOAD_VARIATION.md)** — cut load is half the
  total variation of prefix connectivity. [Global pivot cells](structure/PIVOT_LOAD.md)
  can force Ω(n log n) aggregate load in every hierarchy even when
  local rank pivots solve the instance in linear expected comparisons.
* **[Binary padding](structure/BINARY_PADDING.md)** — exact optimisation on
  binary matroids reduces to instances with linear girth, linear
  cogirth and expanding cuts. Even there quantile cells can leave
  almost all labels incident to improving exchanges.
* **[Cut loads](cuts/CUT_LOAD.md)** — pay for winners across each cut
  in a supplied hierarchy. Linear expected comparisons suffice for
  power-sublinear loads on a balanced tree, even with dense improving
  graphs. [Batch correction](batches/BATCH_CORRECTION.md) repairs many
  predictions together at cost governed by their actual errors.
* **[Exchange boundaries](exchanges/EXCHANGE_BOUNDARY.md)** —
  expected O(n log₂(2+w)) comparisons when improving exchanges at
  one reference basis form a graph of treewidth w. Two extremal
  releases certify decisions through all larger releases.
* **[Spanning active cells](batches/CELL_SPAN.md)** —
  find a subset of all true comparisons preserving any known integral
  monotone submodular value r in expected O(n log₂(2+r/n)) comparisons.
* **[One prediction on the original matroid](repair/REPAIR_FRONTIER.md)** —
  k wrong membership bits cost O(n + k b log₂(2b)) expected
  comparisons to repair, with b = 1 + log₂(1 + log₂ n).
  Includes bounds for low rank, small pivot deficit, hierarchical
  partitions and perturbed binary representations.
* **[Correct guessed edges with set extrema](batches/BUCKET_GRAPH.md)** —
  with W mistakes on n keys, two-sided bucket tests recover every
  direction in expected O(n log₂(2+W/n)) comparisons.
* **[Laminar quotas on repeated keys](batches/LABEL_LAMINAR.md)** —
  arbitrary height and multiplicity in expected O(n log₂(2+r/n))
  comparisons for n labels and rank r. Two opposite samples leave
  only rounding losses. The [submodular span bound](batches/SPAN_BATCH.md)
  transfers a length bound to rank for any restriction-closed class.
* **[Individual occurrence filtering](batches/OCCURRENCE_FILTER.md)** —
  for arbitrary matroids with n distinct weight labels and rank r,
  keep at most 2r occurrences in expectation given a half-sample
  optimum. This gives O(n + r (1 + log₂ log₂(2+r))²) expected
  comparisons independent of the occurrence count.
* **[Many matroids on shared keys](batches/BATCH_BASES.md)** —
  all sorted answers in expected O(n log₂(2+Σ rᵢ²/n)) comparisons.
  Given one optimum this also solves n nearby minor histories of
  length b in expected O(n log₂(2+b)) comparisons.
* **[Sampled subsets can miss a graph of pairs](entropy/SPARSE_PROJECTIONS.md)** —
  the sampling condition below can exempt any O(n) pairs, even at
  unbounded degree, provided each label still has constant coverage.
* **[Entropy deficit on sampled subsets](entropy/PROJECTED_PRIORS.md)** —
  linear expected comparisons if every pair is sampled with constant
  probability conditional on the input and the sampled order has
  O(n) expected divergence from a product order model.
* **[Information shared by two suborders](entropy/SUBORDER_CUT.md)** —
  for any order prior, exact optimisation in O(n + J) expected
  comparisons. J is the mean mutual information between the two
  relative orders after a random red-blue colouring.
* **[Overlapping dependencies on a graph](entropy/GRAPH_ANCHORS.md)** —
  exact linear expected comparisons when each key is independent
  of the vector outside its known bounded neighbourhood.
* **[Independent blocks with arbitrary internal dependence](entropy/BLOCK_ANCHORS.md)** —
  exact optimisation in linear expected comparisons for bounded
  block size. This includes two lists sharing one random permutation.
* **[Hidden mixtures of independent weights](entropy/ANCHOR_INFORMATION.md)** —
  exact optimisation in O(n + log h + D) expected comparisons for
  any order prior at KL divergence D from a mixture of h product
  models. Also tolerates O(n/log n) adversarial moves.
* **[Exact optimisation for independent nonidentical weights](entropy/PRODUCT_EXACT.md)** —
  deterministic, correct on every order, with linear expected
  comparisons for any known product law on the weights.
* **[Predict almost the entire basis in one batch](prediction/PRODUCT_GRID.md)** —
  independent nonidentical priorities with adversarial moves.
* **[Deterministic MST without an approximate queue at runtime](graphic/MST_TABLES.md)** —
  synthesise local searches by backward induction, then finish the
  residual graph with two exact Prim passes.
* **[Checking only the local MST](graphic/MST_ROOT.md)** — discard the frontier
  and growth tree. One traversal from the last vertex finds the exceptions.
* **[Deterministic MST by pairing full arrays](graphic/MST_FLUSH.md)** —
  replace the soft heap in graph exploration and check the boundary
  once at the end. Includes a linear RAM time argument.
* **[Independent block samples](channels/DONOR.md)** — repair a product
  sample to a basis with the original winner marginals. The bound
  is independent of block size.
* **[Switching whole blocks between bases](channels/MASK_SWITCH.md)** —
  independently shuffle each block across a table of bases and
  repair the rows with a logarithmic cost in the table height.
* **[Learning splits from threshold partners](pivots/PARTNER_CODE.md)** —
  a maximum spanning forest pays for finding the hidden intervals.
* **[Caching comparisons through a recursion](rivals/PIVOTAL_TREE.md)** —
  linear total cost for every fixed-radius neighbourhood of frequent
  threshold partners in every ordered slice.
* **[Frequent threshold partners](rivals/PIVOTAL_GRAPH.md)** — when independent
  rounding loses linear rank, many disjoint pairs are often pivotal.
  Cutting these pairs spends a bounded budget across recursive splits.
* **[Repeated greedy tests](rivals/PROBE_STABILITY.md)** — a comparison budget
  from changes to random greedy bases and a test of candidate hard priors.
* **[Menus of candidate bases](prediction/MENU_FILTER.md)** — learn the first
  disagreements, with a bound in terms of affine dimension.
* **[Advancing packets](packets/PACKET_SHIFT.md)** — a deterministic bound
  from one partition into groups with the prefix property.
* **[Growing interfaces](structure/TABLE_PROBES.md)** — deterministic O(n log(k+2))
  comparisons for tree tables with k bits per edge.
* **[A fixed number of heaps](structure/TABLE_RANK.md)** — a tree of submodular
  rank tables gives deterministic linear comparisons with a bounded
  number of auxiliary bits per edge.
* **[Two heaps with transfers](heaps/TWO_HEAPS.md)** — deterministic linear
  comparisons through arbitrary alternations of direct sums, truncations
  and dual truncations above disjoint leaf solvers. Includes a
  [Python implementation](../scripts/two_heaps.py).
* **[Multiscale repair](repair/SCALE_REPAIR.md)** — use finer partitions of the
  original matroid to predict answers deeper in the recursion.
* **[A uniform reference basis prices a split](rivals/FACE_BUDGET.md)** —
  one rank defect controls every release and pays for recursion via
  the number of surviving bases.
* **[Adaptive set extrema](adaptive-tests/GUARDED_CUBES.md)** — even exposing
  short actual certificates on a positive fraction of labels needs
  unbounded rounds at linear query cost on binary matroids.
* **[Local chains and shared deletion](lower-bounds/LOCAL_BLOCKERS.md)** — sort
  selected internal markers while handling arbitrary leaf endpoints.
* **[A multiscale obstruction](trees/TREE_ESCAPE.md)** — two binary bases
  where even n^c extra comparisons for fixed c < 1 leave a linear
  number of targets without fractional blockers.
* **[Binning proof endpoints](lower-bounds/CONE_BINS.md)** — leave the targets
  unclassified and bypass a bounded-radius grouping obstruction.
* **[Random deletion of upsets](lower-bounds/CONE_DELETION.md)** — recover a
  positive fraction of short wins with no hypothesis on loss proofs
  when most downsets meet boundedly many chains.
* **[Fractional countertests](lower-bounds/FRACTIONAL_CLAIMS.md)** — positive
  coverage of short wins suffices if losses block them fractionally.
* **[Two-row projection unions](projections/ROW_SPLIT.md)** — an equivalent
  table problem and a lower bound for fixed witness lists.
* **[A separation on the same binary matroids](interleavings/SPARSE_NOISE.md)** —
  expected linear optimisation on every input and a sorting lower
  bound for grouped projection reports even on random inputs.
* **[Choosing and grouping laminar projections](lower-bounds/MENU_BARRIER.md)**
  — even sublinear advice and large groups can require superlinear
  comparisons for partial optimisation.
* **[A sorting lower bound for fixed laminar projections](interleavings/BRANCH_BARRIER.md)**
  — binary examples requiring Ω(n log n) comparisons to determine the
  individual projected answers, even with comparison sharing.
* **[Largest safe nested quotas](structure/CIRCUIT_QUOTA.md)** — an exact circuit
  test and shortest path algorithm for arbitrary ordered batches.
* **[Lifting paired minors](structure/PAIR_TOWER.md)** — two nested quota problems
  certify winners and losers in the original matroid.
* **[Parallel pairs or a nested staircase](structure/PAIR_STAIR.md)** — two
  unavoidable minors in a long paired sequence and a deterministic
  linear bound for classes excluding both patterns.
* **[Packing ordered minors by repeating a flat](structure/FLAT_PACKING.md)** —
  a rank proof extending the direct-sum result to all minor-closed
  classes excluding a fixed long line or its dual.
* **[Excluding direct sums in binary matroids](structure/BINARY_SPACERS.md)** — how
  two intervening blocks remove a dimension of interaction, extending
  the regular-matroid comparison bound to repeated Fano obstructions.
* **[Constant-error prediction suffices](repair/PREDICT.md)** — a reduction for
  arbitrary matroids, with [single-prediction repair](repair/REPAIR.md) and a
  [lower bound for fixed comparison rounds](lower-bounds/BATCH_BARRIER.md).
