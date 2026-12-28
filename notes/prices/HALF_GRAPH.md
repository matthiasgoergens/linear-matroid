# Two obstructions to short directed exchange paths

**Update.** [Three unavoidable families](LAMINAR_OBSTRUCTIONS.md)
allow the staircase exclusion to be replaced by excluding one laminar
matroid and the dual of one laminar matroid. This gives exact expected
linear comparisons.

Take **any** basis and any matching in its fundamental graph.
Write the matched pairs as (xᵢ,yᵢ), basis label first. Draw i → j
when xᵢ can be exchanged for yⱼ. We measure the shortest directed
distance only between reachable pairs. The matching can leave
arbitrarily many vertices unused.

**Theorem.** On a minor-closed class of finite matroids the following
are equivalent.

1. These directed distances are uniformly bounded over all bases
   and matchings.
2. The class excludes both the cycle matroid of some fan and some
   [nested staircase](../structure/PAIR_STAIR.md) as minors.

There is no representability hypothesis. The fan Fₚ is a path on
p vertices plus a hub adjacent to all of them. The staircase Sₕ
has h ordered pairs, with upper quota j on the first j pairs.

For example on binary matroids it suffices to exclude one fan.
Indeed Sₕ contains U(2,h+1) for h ≥ 2. Contract one member of
each pair from the third onwards and delete one member of the
first pair. The first quota is automatic and every other residual
quota is two. In particular S₃ has a U(2,4) minor. Thus bounded
line length suffices to dispense with the staircase exclusion.

**Application.** On any such class an obstruction to assigning
monotone prices to matched pairs always has bounded size. This
gives a local test in the comparison preparation of §5. The
[packing argument](BINARY_PACKING.md) now gives linear optimisation
in expected comparisons under the same exclusions.

## 1. The path we need

A shortest directed path has distinct vertices. On numbering its
pairs consecutively we have

    xᵢ ~ yᵢ,    xᵢ ~ yᵢ₊₁,    xᵢ ≁ yⱼ for j > i+1.            (1)

Conversely such a list gives a shortest path of that length by
using just those pairs as the matching. Backward chords are allowed.
Transposing the graph and reversing the list preserves (1).

Arbitrarily large fans give unbounded lengths. With the spokes as
basis, match spoke i to the rim edge joining i−1 to i, numbering
the path from zero. On Sₘ₊₁ take one element aᵢ per pair as basis
and call the other bᵢ, numbering from one. We have aᵢ ~ bⱼ exactly
for i ≤ j. Match aₘ₋ᵢ to bₘ₊₁₋ᵢ for 0 ≤ i < m. This proves necessity
of both exclusions.

## 2. From (1) to an induced path or an induced half-graph

If lists (1) can be arbitrarily long, their bipartite graphs
contain arbitrarily long induced paths or arbitrarily large
**induced half-graphs**, with edge rule aᵢ ~ bⱼ iff i ≤ j.

Here we use the infinite traceable graph theorem of
[Galvin, Rival and Sands (1982)](https://www.sciencedirect.com/science/article/pii/0095895682900533),
also stated as [Theorem 1.1 by Cholak, Galvin and Solomon](https://academicweb.nd.edu/~dgalvin1/pdf/traceable.pdf#page=3).
The theorem supplies a half-graph only as a **subgraph**. The
following extraction is important.

Pass to an infinite limit by repeatedly picking a one-pair extension
of the finite prefix still occurring in arbitrarily long examples.
There are finitely many choices at each step. All finite patterns
in this limit occur in the original examples. The sequence
y₀,x₀,y₁,x₁,… is a spanning path. In the absence of arbitrarily
long induced paths, the theorem supplies distinct vertices cᵢ,dⱼ
with cᵢ adjacent to dⱼ for i ≤ j. Every cᵢ has infinite degree,
so is a y by (1), and every dⱼ is an x. Thin to pairs with
both original indices in each new pair more than one above all
previous indices. Then earlier d's cannot be adjacent to later
c's by (1). This gives the required induced half-graphs.

An induced subgraph on specified basis and nonbasis vertices is
realised by contracting all omitted basis elements and deleting
all omitted nonbasis elements. Exchange tests lift by restoring
the contracted elements. An induced path with p basis vertices,
trimmed to start and end there, gives the fan minor by the
[triangle argument](WITNESS_CLOCK.md#4-why-excluding-a-fan-suffices).
It remains to analyse half-graphs.

## 3. A rank test on separated rectangles

Take a large induced half-graph with basis a₁,…,aₙ and columns
b₁,…,bₙ. Project onto row set I by contracting all basis elements
outside I. For equally large row and column sets I,J say the square
is full when the columns in J have rank |I| in this projection.
This is exactly the basis replacement test. It is unchanged by
dropping unused row positions by contraction and unused columns
by deletion.

Call a square separated if every row index is strictly before every
column index. For each m from 1 through h colour each 2m-subset
by fullness of the separated square on its first m and last m
indices. Also include the analogous bit for every interleaving of
m rows and m columns on these 2m positions. The colour vector is
finite for fixed h. Finite Ramsey, applied successively, leaves as many
positions as needed with each colour constant for its size. Work
only with those positions. All separated singletons are full.

**If all h sizes are full, we get Sₕ.** Select h interleaved row
and column positions, one row followed by its column at each step,
with at least h column choices in each gap before the next row,
including after the final row. Construct a staircase one pair at
a time. The first pair works by the edge rule. Suppose m pairs
have been built, m < h. Contract the next row and every later
row, leaving the m old rows. In this projection the next h
candidate columns span rank m, since any m give a full separated
square. For each independent (m−1)-subset H of the old pairs,
some candidate escapes its span. In fact **every** candidate
escapes, thanks to the extra colours.

Write H as
old rows together with some old columns. Completing H by one
candidate to a basis tests a square on the omitted old rows and
the columns of H together with that candidate. Its order pattern
does not depend on the candidate. Hence the successful test for
one candidate holds for all. This works simultaneously for all H.
The new column is independent over all old pairs before the new
row is contracted, by its fundamental circuit. The new row is
too. Taking both is legal exactly when the old independent set
has size at most m−1, by extending it to H and using the escape
test. This proves the quota rule inductively, as in
[paired minors](../structure/PAIR_STAIR.md#when-can-the-next-pair-extend-the-staircase).

## 4. The first failed size gives a fan by switching bases

Otherwise let k+1 be the first failed separated size, so 1 ≤ k < h.
Every separated rectangle, no matter how large, has projected rank
at most k. Otherwise choose k+1 independent columns in the projection
and complete them to a basis using projected rows. The k+1 omitted
rows give a full separated square, impossible.

Take as many consecutive **blocks** as needed, each comprising
k rows Aᵢ followed by k columns Bᵢ, all positions disjoint.
Contract unused rows and delete unused columns. Each Bᵢ is spanned
by the rows through Aᵢ, by the edge rule. It contributes exactly
k ranks over the earlier rows, by its full diagonal square and
independence of later rows over the prefix. Consequently the B
blocks are a second basis and their prefixes span the same flats
as the corresponding A prefixes.

Switch to this second basis. Here is the key locality assertion.

    A₁ ⊆ cl(B₁),      Aᵢ ⊆ cl(Bᵢ₋₁ ∪ Bᵢ) for i ≥ 2.

For i ≥ 2 write Y = Bᵢ₋₁ ∪ Bᵢ. Contract Aᵢ and all later rows.
The projection of Y onto the earlier rows is separated, hence
has rank at most k. Later rows are independent over Aᵢ ∪ Y
since this set is spanned by the row prefix. So contracting just
Aᵢ gives the same bound. Thus

    2k = r(Y) ≤ r(Y ∪ Aᵢ) ≤ k + k.

This proves locality. It is a rank argument, with no matrix
inversion or assumption that nonzero contributions cannot cancel.

In the switched fundamental graph every edge stays in a block or
moves one step. It is connected since the original block graph was
connected and fundamental graph components are matroid components.
A shortest path between the first and last blocks is therefore
induced and has at least the number of blocks minus one edges.
Taking 2p+1 blocks suffices for a fan with p spokes. This finishes
the theorem.

## 5. A local obstruction to comparison preparation

Consider a matching of mutual nonnested contacts in the
[chronological experiment](PRICE_CONTACTS.md). For matched pair i
let [Lᵢ,Uᵢ] be the intersection of its two brackets in actual
rank coordinates. It contains both ranks. A compatible assignment
chooses one number per pair in its interval, nondecreasing along
every arrow. This is possible exactly when Lᵢ ≤ Uⱼ for every
reachable j from i. Take the maximum L over predecessors including
the pair itself for sufficiency.

Suppose directed distances are bounded by D. Incompatibility always
has a witness on at most D+1 pairs, by taking a shortest path from
i to j with Lᵢ > Uⱼ. Its length is at least two since an exchange
arrow directly forces Lᵢ ≤ Uⱼ. This holds **on every submatching**,
using the distance bound afresh after removing pairs.

Here is a deterministic consequence for fixed c,K and η > 0.
Spend O(n (log₂(c+1)+log₂(K+2))/η) comparisons on the
[forecast chain](FORECAST_CHAIN.md), including the compatible
price decoder. Form a hypergraph on any mutual nonnested matching
by placing a hyperedge on each violating directed path of length
at most D. Every subset colourable in c colours without a
monochromatic hyperedge has size at most ηn. Indeed each colour
is compatible by the local test. Its two endpoint masks give the
[common-price components](PRICE_CONTACTS.md#why-paths-are-the-right-test)
without sending the matching. Use a colour or blank per label.
At the later endpoint of each pair predict a grid point of its
earlier partner's component as follows. Keep the intersection of
all earlier reports in that component, initially the full rank
range. The later bracket meets it at the common price. If the
later bracket were strictly internal and smaller by a factor
greater than K, it would nest in its partner as well. Otherwise
it contains an endpoint or one of K equal-piece starts of that
intersection. Send the index. The tape bound follows from
[causal forecasting](FORECAST_CHAIN.md#from-messages-to-marks).
No matching description or hypergraph needs to be learned.

In particular a mutual nonnested matching of size m > ηn has at
least (m−ηn)/(D+1) vertex-disjoint violating paths. Remove a
maximal packing and apply the one-colour test to what remains.
If the maximum such packing over all matchings is at most p,
a maximal mutual nonnested matching covers all mutual nonnested
edges with at most 2(ηn+(D+1)p) labels. The [final searches](FORECAST_CHAIN.md#applying-the-mechanism)
then leave at most another 2ηn exceptional labels to certify
the remaining nonnested edges. Thus it suffices to control
packings of bounded-size obstructions here. The bound on their
size does not itself bound their number.

A separate caveat about [cap windows](CAP_WINDOWS.md) matters.
Successive earlier strict drops give (1) if every descendant is
in the mask used by its ancestor. The masks in the branching
proof can change. That proof alone does not give (1).

## Verification boundary

[HalfGraph.lean](../../LinearMatroid/HalfGraph.lean) checks the rank escape
argument, prefix basis replacement, the two-block rank implication
for every proposed long exchange, the no-shortcut implication, the
path distance calculation and the local price test. The Ramsey
extractions, minor constructions,
graph argument and composition of the preparation are written proofs.
[scripts/check_half_graph.py](../../scripts/check_half_graph.py) tests the switch on products
of two Vandermonde matrices with zero blocks below the diagonal and
tests the staircase basis predicates on an upper triangular example.
