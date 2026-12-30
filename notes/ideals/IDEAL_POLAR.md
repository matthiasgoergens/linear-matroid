# How much do two possible prefixes tell us?

[Directed rounding](../projections/DIRECTED_ROUNDING.md#two-consequences-for-forecasts) uses at most n−1 extra comparisons to achieve floor(V) simultaneously on every surviving ideal.

[Switching an antichain](../lower-bounds/SWING.md) gives linear-cost prediction at
bounded defect with a linear transcript, without a layout. Defect
one admits exact expected linear comparisons on any transcript.

[Pricing comparisons by area](AREA_GAIN.md) gives the precise posterior
objective when only the sum over prefixes matters.

Close the known comparisons transitively. The possible cheap prefixes
are the ideals. For a basis B write D(B,S) = r(S) − |B ∩ S|. Consider

    k = max over ideals S,T of r(S)+r(T)−r(S ∪ T)−r(S ∩ T),
    V = min over distributions of B of max over ideals S of E D(B,S).

The distribution of B may use the known comparisons but cannot see S.
All computation except weight comparisons is free.

**Theorem.** On n labels, for every integer d ≥ 0,

    k/2 ≤ V ≤ d k/2 + (n/2)(7/8)^d.

In particular V is zero at k = 0 and O(k log(2+n/k)) otherwise.
The logarithmic loss is necessary. Even k = 1 allows V ≥ (log₂(n+2)−1)/2.
A connected graphic example has k ≤ 5, V = Ω(log n) and just **one**
[possible-exchange component](../exchanges/SWAP_COMPONENTS.md).

**Algorithm.** Sample B once from the minimax distribution. For every
fixed compatible order the expected sum of deficits on its prefixes is
at most nV. [Prefix repair](../repair/PREFIX_REPAIR.md) gives the exact optimum
in expected O(n(1+V)) additional comparisons. Only the sum matters,
so the basis need not satisfy a simultaneous bound on the worst prefix.
In particular a **real** supermodular approximation of error range d
on the ideals suffices for expected O(n(1+d)) comparisons, even though
[integral rounding](IDEAL_SANDWICH.md) can fail for real coefficients.

These are local estimates. When the logarithm is large one can always
use the [general comparison bound](../general/FLOOD.md). The lower bounds concern
the cost parameter of a particular repair analysis.

## Dual formula and uncrossing

For any law μ of a random ideal S let pₓ = Pr[x ∈ S]. Choose B by
matroid greedy in decreasing p, breaking ties consistently with the
known comparisons. This minimises E D(B,S) since it maximises the sum
of included probabilities. Finite minimax therefore gives exactly

    V = max_μ ( E r(S) − ∫₀¹ r({x : pₓ ≥ t}) dt ).

Indeed B fills each threshold set to rank. The formula only uses a
finite sum over distinct probabilities. The lower bound follows by
putting equal mass on a pair attaining k. Alternatively the sum of
their deficits equals k plus the deficits on union and intersection.

Draw two independent ideals from μ. Form two child laws, one for their
intersection and one for their union. Crucially **the same basis is
optimal for both children**, since their probabilities are p² and
1−(1−p)², both increasing in p. With loss L the expected deficit at
a node and Δ the expected submodularity defect of its two draws,

    L = Δ/2 + (L_intersection + L_union)/2.

Follow an independent fair path in this binary tree of laws. Iterate d
levels to obtain the exact sum of half the mean defects at each level
plus the mean terminal loss. Thus one can replace the worst-case k by
a separate average for every scale. The terminal loss is at most
Σ min(pₓ,1−pₓ) there. The basis fills the majority set to rank and
changing one label changes the deficit by at most one.

For one coordinate start a rational upper bound t = 1/2 on √(p(1−p)).
After intersection multiply t by 7(1+4p)/24. After union use the
same multiplier at 1−p. This works since

    p²(1−p²) = p(1−p) · p(1+p),
    12p(1+p) ≤ (1+4p)².

The multipliers average 7/8. The minority probability never exceeds
the square root. This proves the bound, including when some marginals
are zero or one. Taking d to infinity expresses V as a maximum of
infinite sums of nonnegative mean defects. The maximising law is the
one in the finite minimax problem.

For the assertion about a real supermodular predictor g, add a constant
so that r−d ≤ g ≤ r. Its expected value can only **increase** under
the same fair intersection/union step. At depth j replace each random
ideal by its majority set. The probability of any change is at most
(n/2)(7/8)^j in expectation, by the minority bound. The function is
bounded on the finite lattice. On each majority set g is at most the
count of B there. Expected counts of B are conserved through the
splits, so E g(S) ≤ E |B ∩ S| at the root. This gives V ≤ d.
It includes signed sums of real auxiliary ranks after solving the
positive terms as in the [integral rule](IDEAL_SANDWICH.md).

## A tree hiding one conflict per scale

Use a full binary tree with h internal levels and m = 2^h−1 nodes
numbered 1 through m in symmetric (left, root, right) order. At each
node i make xᵢ,yᵢ parallel, with the pairs independent of each other.
In the partial order require

    all labels of the left subtree < yᵢ < all labels of the right subtree.

There are no further constraints beyond transitivity. In particular
xᵢ is free relative to the other labels of its subtree. An ideal goes
down a single path. If yᵢ is absent the right subtree is empty, and if
present the left subtree is full. The xᵢ bit can be chosen independently
at each visited node.

The defect of two ideals counts pairs on which they take opposite
singletons. While their paths agree they cannot do this, since they
have equal y bits. At the first divergence it can happen once. Below
that split one side of every comparison is full or empty. Thus k = 1.

Choose a fair path and at each visited node take xᵢ alone for a left
step, yᵢ alone for a right step. Every fixed basis misses with probability
one half at each visited node conditional on reaching it. Other nodes
cost zero. Thus V ≥ h/2. In fact equality holds by independently choosing
a fair member of each pair, since every ideal has at most h singleton
pairs. For every deterministic basis there is a path missing at all h
levels. Even a random starting basis independent of the path cannot
improve the mean. Taking independent direct sums of copies adds both
k and V.

## Keeping the possible-exchange graph connected

Use vertices 0 through m. At i keep the two parallel spokes from
0 to i and add another spoke bᵢ. Add the rim edge zᵢ between i and
i+1 for i < m. This is a graphic matroid of rank m. The new comparisons
are the following, omitting nonexistent bounds.

    yᵢ₋₂ < bᵢ < yᵢ₊₁,      yᵢ₋₁ < zᵢ < yᵢ₊₂.

They preserve the old order since the y labels already form a chain.
If an ideal contains exactly the first j labels of that chain, its
old spokes span the first j coordinates. Every new edge present is
supported on the first j+2 coordinates. Its rank therefore exceeds
the old rank by at most two. Apply this estimate on the two positive
terms of the defect and monotonicity on the two negative terms to get
k ≤ 5.

Extend each test path by just the new edges forced by its y prefix.
These add no rank. Every spanning tree can assign each edge to its
endpoint farther from vertex 0 in that tree, bijectively onto 1,…,m.
Replace each added edge by the y spoke at its assigned endpoint,
keeping original spokes unchanged. This gives a basis of the pair
example that meets every test ideal at least as many times. Indeed
an added edge present there has both endpoint coordinates covered by
the y prefix (ignoring vertex 0). Thus the lower bound survives.

To verify connectivity, take the strict predecessors of the two labels
being tested, plus those of any extra specified label and that label.
The following witnesses put the two tested labels simultaneously
available and parallel nonloops after contraction.

* For xᵢ,yᵢ or bᵢ,yᵢ use just their predecessors. All are supported
  strictly before coordinate i.
* For zᵢ,yᵢ additionally take bᵢ₊₁. It supplies coordinate i+1.
  No predecessor supplies coordinate i.
* For zᵢ,yᵢ₊₁ the predecessors already include yᵢ. None supplies
  coordinate i+1.

Hence every new edge and every original pair lies in the same component.

### The area obstruction

One can force the logarithmic loss even when averaging over the
prefixes of a whole order. Add m mutually incomparable parallel copies
of b₁ with no comparison constraints. Each has a possible exchange
with x₁ at the empty prefix. This raises k by at most two. For each
test ideal put it first, then all m copies, then the remaining labels
in a compatible order. At each prefix during the copies any basis can
gain at most one extra hit while rank cannot decrease. A basis using
a copy can first replace it by b₁ for the original test. The expected
area of every fixed or independently randomised basis is therefore
at least m(h/2−1), or Ω(n log n). Averaging gives a worst input for
each distribution of starting bases.

This does **not** prove a superlinear comparison lower bound. The
unconnected pairs take one comparison each. Even in the connected
example, learning the outcomes of all original pairs is cheap. The
obstruction is to using bounded pair defect alone to guarantee
linear area before making more comparisons.

## Checks

[Lean](../../LinearMatroid/IdealPolar.lean) checks the rational minority
decay, the binary tree accounting given the local loss inequality,
the recursive conflict bound and the sum of misses on the full tree.
The probabilistic interpretation, minimax, graphic construction
and comparison consequences are paper proofs.

Run `python3 -B scripts/check_ideal_polar.py` for exhaustive ideal-pair tests
through height four, including connectedness by actual exchange
squares and the best mean loss against the path law. The largest
case has 59 labels and 13,248 ideals before optional area padding.
