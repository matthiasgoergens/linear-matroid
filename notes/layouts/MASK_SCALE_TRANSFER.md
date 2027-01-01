# Reusing predictions across unrelated cuts

[Matching changes](RELEASE_HALL.md) gives linear comparisons under an area bound on just the lifted releases for this order.

The [layout area argument](LAYOUT_SLACK.md) uses nested intervals.
We can replace them by **unrelated partitions at every scale**, even
when their cells are put in different orders. This works because the
same unknown basis controls every transition.

Here is a tree application. Put the n labels on distinct vertices of
a public bounded-degree tree, allowing empty vertices. On deleting
each edge e choose either of its two sides A_e in advance. The choices
need not agree with a rooting. Minimise with a strict order, write G
for the minimum basis, and put

    F(B) = Σ_e (r(A_e) − |B ∩ A_e|).

Write H(m) = 1 + log* max(2,m), with ceiling binary logs. Let J(n)
count iterations of log-star itself to reach at most two.

* On every order, exact optimisation takes expected
  **O(n (1+J(n)) + F(G)) comparisons**. This includes a rooted
  binary hierarchy with total subtree deficit O(n) on the actual
  order. No hypothesis on any other order is needed.
* If max over bases B of F(B) is O(n), the bound improves to
  **expected O(n) comparisons**. This hypothesis can be checked
  without any weight comparisons. Even the tree and orientations
  can be found by unweighted search when such a layout exists.

The second conclusion also holds if for every point z of the basis
polytope some such tree has Σ_e (r(A_e) − z(A_e)) ≤ C n, for fixed
degree and C. The tree can then depend on z. All comparison bounds
are for each fixed input and include all calls to the optimisers.
Preparing a particular layout using weight comparisons costs extra.

## More general mask systems

A mask is a subset of the ground set. The cells of a list of masks
are the classes of identical membership signatures. Consider any
finite menu of mask lists available without comparisons. Assume that
for each positive integer t we can draw a list U_t with

    maximum cell size ≤ b(t) = D^t,
    E Σ_{A in U_t} (r(A) − |B ∩ A|) ≤ F(B)/t.                  (1)

D ≥ 2 is fixed. Use just B = G for the first result. For the
linear result we need a distribution satisfying the bound for all
B, with F(B) ≤ C n. Each scale can use entirely different masks.
We only need the finite range of t used by the algorithm.

For a tree rooted arbitrarily, take edges whose deeper endpoint has
depth equal to one random residue modulo t. Use the chosen sides.
Two vertices have identical signatures exactly when no selected
edge separates them. Every remaining component has at most t levels
below and including its top, so degree at most D gives at most D^t
vertices. Every edge is selected with probability 1/t.

For fixed orientations, maximise F by finding a basis of minimum
total **incidence count** in the chosen sides, a public integer
cost. A tree search can be finite. Prune empty leaves and suppress
empty degree-two vertices, keeping one of the repeated cuts.
Neither operation increases any F. For the basis-polytope variant,
play the finite game of choosing a tree with orientations against
a basis, paying F. Every mixture of bases gives a point z and the
hypothesis gives a response of expected cost ≤ C n. Minimax gives
one distribution over trees with that bound against every basis.
Draw a tree and then an offset. This proves (1) with F(B) = C n.
Equivalently one can search by linear programming at each scale.

## Transfer without nesting

For any list U order its cells by decreasing number of ones, then
lexicographically with zeros first. In each cell contract the union
of **all** earlier cells and delete later cells. The union B_U of
the cell optima is a basis. By [additive refinement](../cuts/ZERO_FIRST.md)
it misses at most the sum of the mask deficits at G. Thus

    E |B_{U_s} △ B_{U_t}| ≤ 2 F(G) (1/s + 1/t).                (2)

This does not need independence. Once one answer is known, restrict
it to each cell of the other system as a forecast. Those forecasts
can be dependent or have the wrong sizes. Their total bit error is
exactly the left side before averaging. All cell minors are specified
by the masks alone. No compatibility of any intermediate bases is
required.

Start with the empty list, whose answer is G and whose size cap is n.
For current cap m above a fixed cutoff set

    p = H(m)^4,      t = p²(p+1),      next cap = D^t.

Draw the next list at this t on the **whole original ground**.
Continue until the cap is bounded, solve the last list directly,
then transfer answers back up. In each step the finer list has
smaller t than the preceding list. Thus (2) bounds expected bit
error by 4 F(G)/t, also for the step returning G. Use fresh coins
in [each repair](../repair/ROOT_REPAIR.md) on each cell of the
target list. Its size is at most m, so a price O(p) per wrong bit
suffices beyond the linear scan. The expected total charge per step
is at most a constant times

    n + F(G) / (p(p+1)).

For large m the next H is at most log*(H(m)) + O_D(1), since two
logs strip off the exponential and the fixed polynomial up to a
constant number of extra iterations. Thus the positive integers p
strictly decrease until the cutoff, and the reciprocal charges sum
to at most one. Two steps reduce the cap to at most log* m for
large m, since D raised to any fixed polynomial in log*(H(m)) is
eventually smaller than H(m)−1. This proves the first bound.

## Linear comparisons from uniform control

The second argument spends more on predictions as the live volume
falls. It is a version of [repair at increasing radii](../repair/RADIUS_REPAIR.md)
where **solving cells replaces sorting cells**. This distinction
matters even with a binary tree, where the cells may grow exponentially.

Consider any m-label minor, written as contraction of C followed by
restriction to V. Extend its order to the original matroid by putting
C first and all deleted labels last, each in a public order. On V the
optimum of this extension agrees with the minor optimum by the greedy
rank test. Draw U_t independently of this extension. Compute B_{U_t}
on the extension and restrict the answer to V. We can do this in
expected O(m L(b(t))) comparisons, with L(x) = H(x) log₂(2H(x)).
Inside a cell process its members of C structurally, solve just the
remaining live restriction by the [general solver](../general/FUTURE_TREES.md)
and ignore the trailing deleted labels. The next cell contracts the
entire previous cell anyway. No comparison involves a missing key.
By (1) the expected bit error is at most 2 C₀ n/t, where C₀ ≥ 1
is the uniform constant. Here n is still the original size.

At depth j starting at zero take t = ceil(512 C₀ · 16^j).
The forecast costs O_{D,C₀}(m (j+1)²) in expectation. Indeed
H(D^t) = O_{D,C₀}(1+log*(j+2)). Apply the
[four-corner algorithm](../repair/SQUARE_REPAIR.md) with sampling
rate 1/16, using these fresh predictions in every child. This
algorithm takes any forecast and, for k wrong bits, produces at most
four recursive calls with expected total size ≤ m/8 + 32k. Other
work takes expected O(m) comparisons. It uses the dual for filtering,
but recursive calls can all be made in the primal orientation.

Write V_j for expected total size at depth j. There are at most
4^j calls. Conditional on their inputs the expected errors per call
are at most n/(256 · 16^j). It follows that

    V_{j+1} ≤ V_j/8 + n/(8 · 4^j),       V_j ≤ n/4^j.

Stop at depth ceil(log₄ n) and sort each remaining problem there.
The expected frontier size is at most one. Summing the quadratic
prices against the geometric volumes proves linearity. All answers
are exact by the finite repair recursion. A random forecast with
small expected error need never be accepted on trust.

One can retain the parameter when the uniform budget is larger.
Put K = max(1, max_B F(B)/n) and use K for C₀. For fixed D the
same proof gives expected **O(n L(K))** comparisons. Indeed
16^j K ≤ max(16^j,K)², so the per-label rate at depth j is
O_D(L(K) + (j+1)²). This bound competes with the general rate on
the original size even when the mean deficit grows.

The proof also allows other cell size bounds b(t) with
Σ_j 4^(−j) L(b(ceil(512 C₀ · 16^j))) finite. For the first bound
one must separately recheck the cap recurrence.

## A tree can save a logarithm in the layout area

Take a complete binary tree T with N vertices. Add an apex and a
spoke to every vertex. Use the graphic matroid, with 2N−1 labels.
Subdivide each edge of T once for the public layout. Put each spoke
at its old vertex and each tree edge at its subdivision vertex.
Every layout edge separates two sets of graph edges meeting only
at the apex and at most one old vertex. Connectivity is at most one
by the graphic rank formula, so either orientation gives F(B) ≤ 2N−2
on every basis.

For **any** fixed line layout, there is a basis with ordinary line
area Ω(N log N). Colour the tree edges with three matching colours
(top down, avoiding the parent colour). Pick a uniform colour and
a uniform endpoint role, parent or child. For each edge of the
matching independently flip a fair coin to replace the spoke at
that endpoint by the edge, starting from the spoke basis. These
are spanning trees since the matching is disjoint. At each line
cut, conditional on the colour and role, one may instead take the
earlier label of each interchangeable pair. This is a feasible
basis, so the expected deficit is at least half the number of
separated pairs. Summing cuts and averaging choices gives at least
1/12 times the sum of distances from every tree edge to both its
spokes. By the triangle inequality this dominates 1/12 times the
total length of T drawn at its spoke positions.

For each rooted subtree of size s ≥ 3, the average line distance
from its root to its vertices is Ω(s) by distinct integer positions.
Bound each distance by the path length in T. Each edge contributes
to these averages with total coefficient at most one, since the
fraction of descendants using it at successive ancestors is at most
1/2, 1/4, 1/8, … . The sum of the nontrivial subtree sizes is
Ω(N log N), proving the claim. Make the resulting basis cheapest
to realise the order. This separates area estimates only. The
graphic example already has linear comparison algorithms.

## Scope and checks

The input-sensitive theorem does not turn small area at G into
uniform control. The extensions in the linear proof can change
the basis. The unresolved case includes finding cheap systems
that work on those extensions without a worst-basis guarantee.

[Lean](../../LinearMatroid/MaskScaleTransfer.lean) combines the
existing additive mask theorem with equal-size and miss-count
identities to prove forecast transfer. It also checks the volume
recurrence and a quadratic price potential. The geometry, minimax
and comparison algorithms are written arguments. The
[reference check](../../scripts/check_mask_scale_transfer.py)
tests 2,000 pairs of unrelated systems on binary and Vámos instances,
including live-minor restriction, and all 128 orientations of an
eight-vertex layout at five spacings.
