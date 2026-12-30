# Round toward the cheaper endpoint

[Merge two bases](PRICE_MERGE.md) in one comparison per disagreement on one side, retaining the better count at every threshold. Different easy matroids can cover different prefixes.

[One spare pair or two passes](QUARTER_REPLAY.md) suffice to reach the optimum on strict half starts. The spare pair also handles non-strict starts.

[Before rounding](TRANSFER_LAYERS.md) we can optimise how far to
move along already known comparisons, using a dual problem on layers.

Start with **any fractional basis** c of a matroid on n > 0 labels.
In at most n−1 comparisons we can return a basis B with these guarantees
on every run, simultaneously.

* B fills every set tight at c.
* For every cheap prefix X of **every** order consistent with the
  new comparisons, |B ∩ X| ≥ c(X).
* The [weighted Hall score](FACE_FLOW.md#a-stronger-weighted-hall-test)
  cannot decrease. This holds at every step, with no need to find the
  score or commit to a cut. Likewise for the movement score from
  any fixed initial point.

If every fractional coordinate equals ½ we compare just the fractional
labels in disjoint pairs, each label once. The **choice** of pairs
can depend on all previous results. This implements the power-of-two
choices idea while preserving feasibility, including when the
unweighted matroid would forbid a fixed pairing.

## The algorithm

Group labels by identical membership in all tight sets U, those with
c(U)=r(U). Each group has integral total mass. Indeed tight sets are
closed under intersection and union by submodularity. Take the smallest
tight set containing a label and remove the union of its tight subsets
omitting that label. The difference is exactly its group. The empty
and full sets are tight.

While any coordinate is fractional, choose two fractional labels in
one group. Such a partner always exists by integrality of the group
sum. Compare them and move as much mass as feasible from the dearer
x to the cheaper y. Explicitly take

    t = min { r(U)−c(U) : y ∈ U, x ∉ U }.

This is positive. The rank bounds, total and hence also box constraints
persist. Every old tight set stays tight and a new one separates x
and y. So the number of groups increases by at least one. Integral
labels never change. In the half-integral case t is a positive multiple
of ½ and the box constraints force equality with ½.

This is a price-directed version of pipage rounding. Computations on
ranks and on the fractional vector cost no hidden price comparisons.
For each actual comparison, every compatible prefix containing x also
contains y. This proves the prefix guarantee, including across all
possible completions after the algorithm stops.

## Why every Hall certificate survives

Use the arrows of [face flow](FACE_FLOW.md). They only disappear,
since the family of tight sets grows. An actual transfer uses an
arrow. Thus a closed set stays closed and never loses mass, which
proves the movement assertion.

For the stronger assertion let ρ be rank divided by n. Take any
donor set D and all its successors P. Enlarge D to Z = D ∪ P.
Transitivity keeps the same successors. The score can only improve.
In general keep any P ⊆ Z containing every successor of Z. Its
certificate is

    b(Z) − a(P) = c(P) − ρ|P| + Σ_{i in Z−P} min(c_i,1−ρ).

Both sets can be kept fixed as we round. If x belongs to P then y
does too, so the first term stays constant. If x belongs to Z−P,
the final sum loses at most t and the first term gains t. If x is
outside Z there is no loss. Extra recipients can be discarded at
the end. This proves monotonicity for the maximum as well.

For a terminal basis B the test uses only its improving fundamental
exchanges. It follows that **any construction of a good fractional
Hall score can be followed by this elementary pairing algorithm**.
Only then do we need a cover computation to get the contraction and
certified deletions. The guarantee does not extend to arbitrary
one-way transfers that break existing tight sets.

## Two consequences for forecasts

1. Take c to be an average of any family of candidate bases with
   arbitrary mixture weights. On every surviving prefix the new
   integer deficit is at most the **floor of the average deficit**.
   In particular it vanishes whenever that average is below one,
   simultaneously over all such prefixes. With two equally weighted
   bases the cost is half their symmetric difference. Every prefix
   filled by one and missed by just one unit by the other is fixed.
2. Take a minimax fractional point in the [ideal problem](../ideals/IDEAL_POLAR.md).
   After at most n−1 more comparisons we have a single deterministic
   basis of deficit at most floor(V) on every remaining ideal, where
   V is the original fractional bound. This changes the transcript.
   When V < 1 this is an exact deterministic solver. In general
   [prefix repair](../repair/PREFIX_REPAIR.md) takes at most floor(V)
   rounds of batched updates, with expected O(n(1+floor(V))) comparisons
   including rounding. Only the rounding and round bound here are
   deterministic.

## Beyond reversible designs

On the [relaxed staircase](PAIR_SLACK.md) the directed construction
there can be realised by this very algorithm. Use the specified
winner-loser pairs within each run first, matching early-half losers
to later-half winners. Reserve the extra early winner and one later
winner of the first run, and one early loser and the extra later
loser of the last run. Compare the two reserved pairs last.

Every within-run move shifts right, so all proper level-prefix bounds
retain at least one unit of slack. After the first cross-run move
they retain at least half a unit. Thus at every step either direction
is initially feasible on the two still fractional labels by the
prefix and box description. The step reaches the desired endpoints,
and the terminal basis is optimal. This uses the known run layout
and may first check the price promise as in the example. The same
full pairing with all outcomes reversed is infeasible for large runs.

## A strict increase even with the worst pair choices

In the cycle matroid of K₄ name the edges in increasing price order
a,b,c,d,e,f so the triangles are ade, bce, acf, bdf. Start all
coordinates at ½. Every nonempty proper set has rank strictly above
half its size. Hence the initial arrow graph is the complete order
and H = ½ by the matching formula.

Every terminal basis has H ≥ 1. Otherwise the [path formula](FACE_FLOW.md#paths-and-the-worst-completion-of-the-pair-outcomes)
would give a single path on the three compared pairs, since the
integral score equals movement from the half vector. The price
intervals of consecutive pairs in that path are disjoint and ordered.
This forces the pairs ab, cd, ef. Whichever is compared first, the
two triangles containing its cheaper but not its dearer member
become tight. They separate both remaining pairs. So this transcript
is impossible. The finite check finds terminal values 1 and 3/2.
Taking direct sums scales the improvement linearly.

## What remains open

The choice of pairs matters. Can we force a linear **expected terminal
score** on the promised instances of the power test, using arbitrary
fractional starts and O(n) preparatory comparisons? This would suffice
for general linearity. Even on a strictly dense half start, can we
always reach the optimum by some sequence of legal pair choices if
given the order for free? The second question concerns representability
only. In the non-strict case every initially tight set must stay tight,
so an optimum missing one is immediately unreachable.

[Lean](../../LinearMatroid/DirectedRounding.lean) proves preservation
of the cut along a run and constructs a bounded comparison tree given
the two endpoint moves and decreasing dimension. The geometric
existence argument and applications above are written proofs.
[Exhaustive checks](../../scripts/check_directed_rounding.py) cover
7,770 moves over four-label quarter-grid starts and six-label binary
half starts. All 30 strictly dense labelled six-element binary cases
admit a path to the optimum. This is finite evidence only.
