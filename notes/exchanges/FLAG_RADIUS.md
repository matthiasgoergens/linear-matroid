# How well can we predict a whole chain of greedy answers from ranks?

[One comparison per outsider](../ideals/ANCHOR_RADIUS.md) attains the exact minimax error even against predictors given all slots among sorted anchors.

We can compute the exact minimax error of a [level forecast](SCORE_LAYERS.md)
before seeing any prices. The individual worst cases fit together even
though the same hidden order drives all the solves. Two consequences
are an optimal deterministic forecast against randomised competitors
and a shortest-path algorithm for fitting auxiliary shuffles to a
desired decomposition.

## The prediction game

Take matroids M₁,…,Mₖ on the same n labels E, with ranks rⱼ.
Each successive matroid is a quotient of the preceding one, meaning

    rⱼ₊₁(V) − rⱼ₊₁(U) ≤ rⱼ(V) − rⱼ(U)       whenever U ⊆ V.

Run greedy in the same hidden strict order on all of them. The winning
sets Wⱼ are nested decreasing by the rank test. Predict the number
f(x) of wins of each label. Loss is total absolute error. No comparisons
are permitted in this game.

For each j take the largest minimiser Pⱼ of

    2rⱼ(P) − |P|.

**Theorem.** Guess z(x) equal to the number of indices j with x outside
Pⱼ. Its worst error is exactly

    R = Σⱼ [n − |Pⱼ| − rⱼ(E) + 2rⱼ(Pⱼ)].

Every randomised forecast has expected error at least R on some fixed
order. All choices of the algorithm are free rank computations.
Randomisation here is over predictions before the order is observed.
There is no such lower bound after comparisons.

For example, when each matroid is uniform of rank dⱼ, the contribution
is min(dⱼ,n−dⱼ). For a direct sum use this rule separately on each
uniform part. Even when the overall rank is half, the prediction
can be accurate if most parts are almost full or almost empty.

## One worst order for every threshold

For any integer forecast z in [0,k], put Yⱼ = {x : z(x) ≥ j}.
Absolute error is the sum of the Hamming errors at these thresholds.
Writing Sⱼ = E − Yⱼ, the jth error is

    |Yⱼ| − rⱼ(E) + 2 |Wⱼ ∩ Sⱼ| ≤ |Yⱼ| − rⱼ(E) + 2rⱼ(Sⱼ).       (1)

Order labels by increasing z. Every Sⱼ is now a prefix, so all these
bounds are simultaneously exact.

Largest minimisers exist by submodularity and are nested increasing.
Indeed, for earlier rank a and later rank b,

    a(P ∩ Q) + b(P ∪ Q) ≤ a(P) + b(Q).

Use submodularity of a and the quotient inequality on Q ⊆ P ∪ Q.
Thus if P,Q minimise their respective objectives, their intersection
and union also minimise the respective objectives. Largest choices
give P ⊆ Q. Hence we really can take Sⱼ = Pⱼ at every threshold.
This proves the deterministic result.

## A single hard distribution for all guesses

Add a free matroid at index 0 and all loops at k+1, with P₀ empty
and Pₖ₊₁ = E. On the layer T = Pᵢ − Pᵢ₋₁ form A and B by contracting
Pᵢ₋₁ and restricting to T in Mᵢ₋₁ and Mᵢ respectively. B is a quotient
of A. For every U ⊆ T,

    2r_A(U) ≥ |U|,        2r_{B*}(U) ≥ |U|.

For the first inequality add U to the earlier minimiser. For the
second remove U from the later minimiser, obtaining
2(r_B(T)−r_B(T−U)) ≤ |U|.

**Layer lemma.** There is a random subset Sᵢ independent in A and
spanning in B, with inclusion probability exactly 1/2 at every label.

To prove this, take any signed linear objective on T. On its positive
part select a maximum weight A-basis of the restriction. This earns at
least half the total positive weight by the prefix rank inequalities
(sum the successive weight differences times the greedy prefix counts).
It spans the positives in B as well. Include zero-weight labels when
they extend the independent set in A, so all nonnegative labels are
now spanned in B. Among negative labels omit a maximum absolute-weight
basis of the restriction of B* to those labels. This saves at least
half the absolute negative weight. The remaining negatives are a basis
of B after contracting all nonnegatives, by duality. They extend the
selected nonnegatives independently even in A by the quotient inequality.
The resulting set is feasible and attains at least the value of the
all-halves vector. Finite convex separation therefore puts that vector
in the convex hull of feasible indicators, proving the lemma.

Choose such sets and list S₁,…,Sₖ₊₁ first, then all unchosen labels.
Internal tie orders are arbitrary. For each j simultaneously,

* the chosen labels through j span Pⱼ in Mⱼ, since each layer spans
  over its predecessors at entry and retains this property in every
  later quotient,
* every chosen label from a later layer wins in Mⱼ, since its layer
  was independent over the entire preceding prefix at index i−1,
  hence also at j ≤ i−1.

Consequently Wⱼ saturates Pⱼ. Inside Pⱼ only chosen labels can win,
and outside Pⱼ all chosen labels win. Each predicted bit is thus a
median under this common law. The proposed prediction suffers R on
every such order by (1), and no other prediction has lower mean loss.
This also handles real guesses by rounding between adjacent integers
with the appropriate probabilities, preserving absolute loss against
integer targets after clipping. No assumption about the existence of
two complementary feasible layer sets is needed.

## From ordered buckets to auxiliary shuffles

Suppose comparisons have identified ordered buckets within each of
two colours. The two internal orders inside the buckets remain hidden.
A grid path interleaves whole buckets, preserving bucket order on each
side and true order within buckets. Choose k paths so that as j grows,
every blue bucket has weakly more red buckets before it.

Take the auxiliary optimum Hⱼ of each path. In a blue bucket the
winners are the greedy basis after contracting all preceding buckets,
so the successive matroids are quotients. In a red bucket use the
**losers**, running greedy in the dual in reverse order and contracting
the following buckets. Their matroids are also successive quotients.
Thus the scores counting blue wins and red losses satisfy precisely
the validity conditions of [score layers](SCORE_LAYERS.md). In
particular a same-colour improving exchange would improve Hⱼ in its
own path order.

Apply the theorem separately in each bucket and sum R. This gives
the optimal worst-case score forecast for these paths, even against
randomised guesses when all bucket permutations are possible. For
the lower bound take the product of the hard laws, reversing red
orders. Any additional comparisons already made can only help the
upper bound. Solving the forecast layers gives at most 2R wrong
membership bits on the original order. Settling only layers whose
red or blue answer passes verification costs expected O(n) additional
comparisons and has the same error cap on the reports. The number
of reports still matters.

## Fit the paths to a proposed partition instead

Fix arbitrary desired scores z, for example scores making all layers
small. At each threshold j give each bucket step on the grid the cost
on the right of (1) using the minor at that step and the guessed bits.
The cost is computable from ranks. **The minimum worst total distance
to a nested family of k path answers is the sum of k independent
shortest-path distances.** This value stays the same even if one
can choose the explaining paths after learning all bucket orders.

First, increasing z inside every blue bucket and decreasing z inside
every red one simultaneously attains (1) for every step of every
path. Thus hindsight cannot improve the worst case.

Second, sort any two adjacent paths pointwise, giving the earlier
threshold the path with fewer red predecessors at each blue step.
This takes the lower and upper grid boundaries of the two paths,
exchanging stretches between common vertices. At each red step the
earlier threshold gets fewer blue **successors** as well. In either
colour it therefore gets the stronger rank a and the later threshold
gets its quotient b. Since the complements S ⊆ T of the two guessed
sets are nested, this costs no more even at a step that switched,

    a(S) + b(T) ≤ b(S) + a(T).

The other terms in (1) sum to the same value. A fixed sequence of
adjacent compare-exchanges sorting k numbers sorts the paths at
every blue step simultaneously. Starting from independent minimisers
therefore gives nested minimisers. This procedure also works in a
common grid subgraph since it only switches paths at shared vertices.

These calculations cost no weight comparisons once the buckets are
known. They do not yet give a cheap way to find buckets and forecasts
with sufficient reporting yield on every matroid.

## Checks

[FlagRadius.lean](../../LinearMatroid/FlagRadius.lean) proves nesting,
the half-rank arithmetic, the rank steps for spanning and independence
in the common order, weighted prefix accounting, the median inequality
and path uncrossing at a step. Convex separation, assembly of the
distribution and the grid algorithm are written arguments.
[The exhaustive check](../../scripts/check_flag_radius.py) covers all
4,096 binary matrices with four 3-bit columns under successive coordinate
projections. It checks 98,304 orders and 173,376 constructed witness orders.
[The grid check](../../scripts/check_flag_paths.py) compares the shortest
path formula with hindsight optimisation for all internal orders on
100 seeded binary examples, totalling 576,000 nested path pairs with orders.
