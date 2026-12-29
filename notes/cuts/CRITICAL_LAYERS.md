# Almost all labels must lie in repeated hard minors

[One public basis](PUBLIC_DENSITY.md) simultaneously nearly fills all hidden block ideals and limits cross-block exchanges to sublinearly many chains.

Suppose the general expected linear comparison conjecture fails.
Use the uniformly dense instances and priors from
[critical density](../prediction/CRITICAL_DENSITY.md), of rank
ceil(θn), with θ in [1/2,23/24]. All orders are strict with public
tie breaks. Only weight comparisons count. Score a subset of
guessed winners by its size minus 24 times its false positives.

**Theorem.** Along a subsequence, on a draw with optimum G, one can
pack disjoint blocks covering n−o(n) labels in expectation. Project
onto each block U by contracting G outside U and deleting the other
exterior labels. There are parameters j tending to infinity such
that the following conditions hold simultaneously.

* Each projection N is connected, has size s > j and rank r, and
  **no** randomised predictor using at most js expected comparisons
  on every order guarantees expected score at least r/j on every
  order of N.
* Uniformly over the retained blocks, r/s tends to θ. Every subset
  A of a block has rank at least θ|A|−o(s) in N, with a uniform
  error coefficient. In particular the blocks have diverging
  worst-input exact comparison cost per label.
* Group the blocks by **exact size and rank**. Within each group
  they split into ordered layers of at least 2^(js) blocks each.
  Each layer projects to the direct sum of its blocks. Within the
  group all interblock exchanges go strictly forward through the
  layers. Thus, in the projection onto this group, contracting the
  previous layers and restricting to the current layer exposes
  exactly that direct sum.

All these projections use **one** basis. Across different groups
there is still a common acyclic order on blocks, though the layers
for different groups need not be compatible as indivisible units.
Even one order with this coverage gives a structural obstruction
without probabilities. The individual hardness is for worst orders
on each block. We do not infer hardness for their induced posteriors.

Compare [packing depth](PACKING_DEPTH.md). Here the summands
themselves must resist comparison algorithms and almost all the
ground set must participate. The conclusion permits many layers.
It does not require one direct sum to occupy a constant fraction.

## 1. Close on failure of a prediction guarantee

Fix an integer j ≥ 2 for now. Call a matroid on s labels easy if
it has the predictor in the first bullet (cost ≤ js and score ≥ r/j).
This is an unweighted predicate. One can use finite mixtures of
comparison trees with redundant comparisons pruned and solve a
finite rational feasibility problem. Rank zero and all sizes up
to j are easy by abstention or sorting.

Use [component closing](../general/SEAL.md#1-describe-the-hidden-partition)
at G. Start with isolated winners. Insert outsiders in increasing
order, joining all their still present neighbours in the fundamental
graph. Remove the component just formed precisely when its projection
fails the easy test. All remaining components are easy by induction.
Every closed block has a trigger, the outsider just inserted.
Deleting that trigger leaves a direct sum of easy pieces, since
projections compose. Terminal components are easy too.

Order closed blocks by reachability of crossing exchanges from winner
to outsider. This is a strict partial order respected by trigger
times. Each closed winner is cheaper than its own trigger, which is
cheaper than every external neighbour of that winner. Terminal
winners have no external neighbours.

## 2. Cheaply ordered blocks carry negligible rank

For each type (s,r), select any union of at most

    w(s) = 2^((j+1)s)

chains of blocks of that type, using the reachability order above.
Let Q count the winners in all selected blocks and all terminal
components. **Even maximising in hindsight, E Q = o(n) at fixed j.**

First encode the selected trigger order. The basis, block forest
degrees, trigger mask and selection mask cost O(n) bits by the
[forest decoder](../general/SEAL.md#2-send-the-partition-in-linear-bits).
The decoder now knows the poset and types. Find any cover of the
selected blocks of each type by at most w(s) disjoint chains.
In true trigger order send s and r in unary and the chain index
in (j+1)s bits. Pop its first unused block. The total cost is
O(jn). A rank mask supplies the selected triggers' absolute ranks.

Give each selected winner the gap just before its trigger. Protect
all its arrows into that trigger or outside the block. At each
outsider take the maximum incoming protected price or zero.
These satisfy the price inequalities on every protected arrow.
Enumerate all messages. For any fixed ε > 0,
[price search](../prices/PRICE_CHAIN.md) uses O_{j,ε}(n)
comparisons and certifies the protected arrows outside an
exceptional set of at most εn vertices. We never see the message.

**Public search.** Choose any basis B, disjoint pieces of labels
whose projections at B are easy, and at most εn exceptional labels.
Require that every exchange from a piece's basis row to an outsider
outside that piece is certified forward unless an endpoint is
exceptional. Maximise the total rank of the pieces. The true
terminal components and the easy pieces after deleting selected
triggers witness at least Q. The triggers are outside the pieces.

Run the easy predictors on these full public pieces. Write F for
the union of their exact local optima, used only for analysis.
We claim that at most 2εn members of F are outside G.

* Inside each piece contract its exceptional basis rows. The new
  optimum is contained in the old one and loses exactly the number
  of contracted rows. Delete exceptional outsiders, losing at most
  one further old winner per deletion.
* We now have precisely the projections onto the surviving pieces
  at B. In the whole matroid with all exceptional outsiders deleted,
  each surviving local winner is a winner by the
  [nomination argument](../general/CELL_CLOSING.md#2-find-a-public-family-of-disjoint-small-or-easy-problems).
  Indeed the local test contracts all exterior basis rows. Every
  cheaper exterior outsider is spanned by those rows and cheaper
  local rows, by the certified exchanges. Undoing the exterior
  contractions only helps the rank gain.
* Restoring the deleted outsiders loses at most their number again.

Consequently expected score on the original instance is at least
E Q/j − 48εn. This uses the predictors on the **unedited** pieces.
No inheritance of their guarantee under minors is assumed. The
critical prior bounds the score of every fixed linear-cost experiment
by o(n). Let n grow first and ε decrease second. This proves the claim.

## 3. Layer the remaining blocks

In each type with m blocks, successively remove chains longer than
m/w(s) until none remain. The removed chains are a legal selection
for Section 2. In the remaining induced poset assign to each block
the length of a longest chain ending there. Equal heights form an
antichain and there are at most m/w(s) levels. Discard levels with
fewer than 2^(js) blocks. This loses at most m/2^s blocks of that
type, hence at most 2^(−j)n labels overall.

An antichain has no crossing exchanges. Its projected fundamental
graph separates, proving the direct sum assertion. Every prefix
of levels in the type projection is spanned by its own basis rows
since no later row points back. Contracting it is equivalent on
the rest to contracting those rows and deleting its outsiders.
Restricting to the next level gives the stated projection, since
later basis rows are unnecessary to span that level's outsiders.

## 4. Turn rank coverage into label coverage

For every fixed δ > 0 and all sufficiently large j, **every**
noneasy N satisfies, simultaneously for every subset A,

    r(N) − r_N(A) ≤ θ(s−|A|) + δs.                              (1)

Otherwise put b = θ+δ/2 (take small δ). Contract a maximiser C of
b|C|−r_N(C). Every subset in N/C has rank at least b times its
size. The remaining size is at least δs/2, since

    s−|C| ≥ r(N)−r_N(C)−b(s−|C|)
           ≥ r(N)−r_N(A)−b(s−|A|).

By [easiness above θ](../prediction/CRITICAL_DENSITY.md#what-counts-as-easy)
there is a fixed linear-cost predictor with score at least a positive
constant times this remaining size. All contraction winners lift.
For sufficiently large j this meets both budgets, a contradiction.

Take a diagonal subsequence with j growing, E Q/n tending to zero
and δ tending to zero in (1). Write M for the missing volume and
L for the sum of (θs−r)₊ on retained blocks. By (1) with A empty,
the sum of positive rank excesses is at most δn. Total rank is
at least θn and missing rank is at most Q + 2^(−j)n. Hence

    θ M + L ≤ Q + 2^(−j)n + δn.

Both expectations are o(n). Discard entire types where (θs−r)/s
exceeds a slowly vanishing threshold, for instance the square root
of E L/n plus 1/j. This loses o(n) further labels in expectation
and preserves the layer sizes. Subtract (1) from the resulting
lower bound on r to obtain approximate uniform density.

The remaining obstacle is that the basis determining these groups
is hidden. Even knowing that a layer exists does not locate its
labels or reveal their internal optima.

[Lean](../../LinearMatroid/CriticalLayers.lean) checks prediction
transfer through the three changes of answer, the chain count,
level separation, small-level loss and density arithmetic. The
pricing, structural and asymptotic arguments are written proofs.
