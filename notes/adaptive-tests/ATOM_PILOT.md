# Sample the constraints too

[Two price bounds per sample](../repair/PRICE_BRACKETS.md) handle repeated keys by shifting the hidden modular cost before minimisation.

[Slicing the presentation](ATOM_SLICES.md) extends this comparison
bound to all minors and charges disjoint slices together.

[Exchange witnesses](ATOM_BARRIER.md) rule out the small-W criterion
for exact whole-rank presentations on random binary matroids. Allowing
a small aggregate error changes the answer on those instances.

In [capacity scaling](SCALED_PILOT.md) a vertex sending one unit
along each of d arcs could cost d in prediction error. Toss a coin
for each unit of capacity, independently of the labels. A surplus
on one arc can then pay for a shortage on another at the same
vertex. The new charge there is proportional to √d.

Write H = 1 + log* n and P = ⌈H log₂³(2H)⌉. All comparison bounds
are expected on each fixed strict order with free structural work.
The algorithms return the exact minimum basis.

* In a directed capacitated network with a common sink, fix **any**
  routing of the n-label problem's optimum by simple paths. Let d_v
  be the number of paths leaving v on a finite-capacity arc.
  The cost is O(n + P Σ_v √d_v). Arbitrary uncapacitated arcs
  are free in the sum, including eligibility lists.
* Suppose labels can each use one of a specified set of h resource
  types. We can assign labels to any number of colours. In each
  colour, the types used must be distinct and independent in that
  colour's given matroid on the types. For any assignment of the
  optimum let d_v count uses of type v over all colours. The same
  bound holds, hence O(n + P√(hr)) at rank r. **All the colour
  matroids can be different.** No multiplicity assumption is needed.

For example, if paths use O(1) finite arcs each, O(n/P²) distinct
tails suffice for linear comparisons, even with Θ(n) used unit arcs.
The old per-arc sum can be Θ(n) here. In the resource example the
same number of types suffices regardless of the number of colours.
These are improvements of the stated bounds, without any claim that
the examples require these algorithms.

## The sample lemma

Use hidden bits z and visible labels X, grouped into disjoint blocks.
Present rank as the minimum over z of a sum of integer submodular terms.
Each block has one term F_b(X∩b,z) with visible increments zero or
one and F_b(∅,z)=0. All remaining terms depend only on z. Arbitrary
overlaps on hidden bits are allowed. Write f_i for all these terms.

We may fix some hidden bits and shift constants in the hidden terms
so every term is zero at the empty joint input and the minimum at
the full input is attained with all remaining bits on. Indeed the
greatest minimisers are nested by intersection and union, so fix
bits present at the initial greatest minimiser or absent at the
final one. The initial minimum is zero. The changes are public.

Let G be the true optimum. Assign to each term a signed rational
vector a_i on the hidden bits, with the following properties:

    Σ_i a_i = 0,
    f_i(X,z) ≥ pay_i(X) + a_i(z)                         (1)

where a_i(z) denotes a coordinate sum and pay is the count of G
in the visible input of that term, zero for a hidden term.
For each true prefix there is a common z attaining equality in
every term, since summing gives a tight bound at a minimiser.

Such vectors exist. The joint vector (1_G,0) satisfies all subset
bounds for the total function by the minimum formula, with full
equality by the preprocessing. It is a convex combination of joint
greedy vectors. Indeed the greedy vector in decreasing coefficient
order maximises any linear functional under those bounds by prefix
telescoping, and finite-dimensional separation gives the assertion.
Use the same rational mixture separately on each term. Only its own
block contributes at each visible coordinate. This proves (1).
Alternatively, any explicit supports with common tightness suffice,
without preprocessing.

Independently keep each term with probability p. Thus each visible
block is present with probability p, and we also sample the hidden
terms. The sampled objective minimised over z, minus its value at
the empty input, is a matroid rank on the retained labels. Partial
minimisation preserves submodularity and the visible increments are
still integral between zero and one. For fixed hidden coins it is
a restriction of one matroid on **all** labels, since absent blocks
would contribute zero. Let S be the retained labels and B the
sampled optimum. Put

    W = Σ_j √(Σ_i a_ij²),     w = Σ_{kept i} a_i.

**On each draw**, |B △ (G ∩ S)| ≤ Σ_j |w_j|. Indeed subtract w(z)
from the sampled objective. At every retained prefix this corrected
minimum counts exactly the retained true winners. The lower bound
is (1), and equality holds at a minimiser of the corresponding
original prefix. Along an increasing chain of hidden sets the
modular correction gains at most the sum of its positive coefficients
and loses at most the sum of its negative magnitudes. Applying
[projected variation](PROJECTED_VARIATION.md#1-a-contraction-theorem)
in both directions proves the claim. Normalising constants cancel.

Each w_j is centred with variance p(1−p) Σ_i a_ij². Thus

    E |B △ (G ∩ S)| ≤ √(p(1−p)) W.                         (2)

The prices are used only in the analysis. In particular the sampled
objective does not depend on G, its support or its routing.

## Exact recovery

Take nested fair block thinnings down to depth ⌈log₂(2n)⌉, and at
depth t retain each hidden term independently at rate 2^(−t),
independently of **all** block coins. Use everything at depth zero.
Solve the deepest sample by sorting. For block sizes bounded by a
constant, the second moment of this last sample size is bounded.
Ascend one level at a time, keeping the exact answer at each step.

On parent labels predict using the child model with the queried
block forced present. For singletons use the ordinary batched span
filter. For bounded blocks use the two spanning queries per label
in [block sampling](BLOCK_PILOT.md#3-exact-comparison-budget)
with q=1, since here all proxy increments are bits. In detail, for
a missing block and queried label take Y equal to its cheaper
blockmates. For Y and for Y plus the label recover the rank after
adjoining the cheaper part of the child basis. The difference is
the requested bit. The cited queries cost expected O(1) per parent
label in aggregate for bounded blocks.

Conditional on parent labels and hidden coins, a block's forced
prediction is independent of its own last thinning coin. On retained
blocks it agrees with the child. If e_t denotes the expected sample
error in (2), the expected discrepancy with the actual parent answer
is therefore at most 2e_t + e_{t−1}. Repair using the
[ordinary repair bound](../repair/REPAIR_FRONTIER.md) with [FLOOD](../general/FLOOD.md)
as terminal solver, at expected cost O(parent size + P times errors).
The parent sizes sum to O(n) in expectation and Σ_t e_t = O(W)
by (2). This proves **O(n + P W)**. Use the minimum with other
algorithms by time sharing. No difference in hidden assignments is
ever charged directly.

## Directed paths

Use the cut formula of [capacity scaling](SCALED_PILOT.md#directed-networks).
Keep only source sides closed under uncapacitated arcs and excluding
the sink. Equivalently add fixed penalties n+1 per violated arc
in both the original and sampled objectives. They cannot occur in
a minimum. On closed sides a label term is [x present, start outside]
and a unit arc term is [tail inside, head outside]. The public rule
retains Binomial(c,p) capacity on an arc of capacity c.

For the proof allocate distinct units to the routed winners.
Associate to each winner its initial uncapacitated stretch up to
the first finite tail or the sink. Associate to each used unit
its following uncapacitated stretch up to the next finite tail
or the sink. Give the label hidden vector −1 at the first tail,
and each used unit +1 at its tail and −1 at the next tail, omitting
sink coordinates. Other terms have zero support. The vectors sum
to zero by telescoping.

On closed sides these are lower supports: a start inside forces
the first tail inside, and a finite head inside forces the next
tail inside. A stretch to the sink forces its initial vertex
outside. Thus each term dominates its pay plus the stated potential.
Summing gives common tightness at every optimal prefix cut. For
the corrected minimum argument with hard constraints one may keep
the fixed penalties even after correction: on any side the total
possible deficit in these termwise inequalities is at most n per
violated arc, since a simple path traverses it at most once and
only a stretch containing a violation can cause a deficit. The
penalties therefore restore the joint lower bound on every side.

At v there are d_v positive and d_v negative units of support
on distinct coins. Hence W = Σ_v √(2d_v). This argument permits
unused capacities of arbitrary size. Neither their number nor their
total appears in W.

## Shared resource types

For label x with eligible types D_x take the term
[x present, D_x not contained in z]. For each colour take its
rank r_i(z). These terms are submodular. The minimum formula gives
the assignment rank. For example apply matroid intersection to
triples (label, eligible type, colour), with one side enforcing
distinct labels and the other a direct sum of colour matroids
with parallel copies per type. In the min-max formula the first
side pays for labels with any triple on that side. Move all triples
of paid labels there. The second side then pays the sum of ranks
on the union of the remaining labels' eligible types, exactly the
minimum over z. Equivalently any z pays for labels with an option
outside z and all others use only z. We use the usual finite
matroid intersection rank formula here.

Give each assigned label −1 at its assigned type and its colour
+1 there. An assigned label whose term vanishes when present must
have its assigned type in z. Each colour's assigned types are
independent, so their count in z is bounded by the colour rank.
This proves (1) and balance, with W = Σ_v √(2d_v).

## Relevance to arbitrary matroids

It would suffice on every input to prepare such a representation
with bounded blocks and E W ≤ n/256 in expected O(n) comparisons.
In fact use only a single p=1/16 sample, solving its matroid
recursively. Forcing each block gives expected error ≤ √15 E W
by the same coin identity. One [repair square](../repair/SQUARE_REPAIR.md)
at rate 1/4 gives expected combined ordinary input, including
the pilot, at most

    n/16 + n/2 + 8 √15 E W < 0.69 n.

All remaining comparisons cost expected O(n). Proper termination
follows by truncating the recursion at a fixed depth with sorting
and choosing depth large enough to absorb its cost. If a child
can repeat its parent, assign the remaining depth budget to every
child. The geometric volume estimate holds conditionally.

Every matroid admits the tautological presentation with one hidden
copy per label, singleton penalties and its own rank as one term.
Its obvious supports charge √2 per winner. No general construction
of the small W presentation is known. This criterion prices how
often the *same hidden coordinate* absorbs many independent small
contributions of both signs.

[Lean](../../LinearMatroid/AtomPilot.lean) checks preservation of tight
support on subsamples and the signed second moment, complementing
the [correction bound](../../LinearMatroid/BlockPilot.lean). Support
existence, application to networks and resources and comparison
accounting are written proofs. [Tests](../../scripts/check_atom_pilot.py) exhaust
both sets of coins on small seeded instances, checking the pointwise
imbalance bound against cut oracles and independent witness searches.
