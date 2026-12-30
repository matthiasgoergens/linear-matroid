# Merge two forecasts without knowing the optimum

[Merge before lifting](VIRTUAL_MERGE.md) can reduce q comparisons to one. Clamping a running count on a single worst order gives the exact relaxed preparation distance.

[Distance to a dominating basis](MERGE_DISTANCE.md) equals the worst separate distance over compatible orders. A single change after a merge can force a full rank of new comparisons even for spanning trees.

Minimise with a strict order, breaking ties publicly. Only comparisons
cost anything. Suppose different algorithms are good at different
price thresholds. Can we keep the best of each without finding out
where each is good?

**Yes.** Given two bases A and B of an arbitrary matroid, in |A−B|
comparisons produce a basis C with

    |C ∩ P| ≥ max(|A ∩ P|, |B ∩ P|)

for every cheap prefix P of every order consistent with the answers.
The winners of the comparisons, together with A ∩ B, form C.
[Directed rounding](DIRECTED_ROUNDING.md) applied to the midpoint
guarantees the rounded average. Here we get the maximum.

## Two copies, one change

Pick any x in A−B. Find y in B−A such that both A−x+y and B−y+x
are bases. The [symmetric exchange proof](QUARTER_REPLAY.md) lets us
prescribe x. This search uses only unweighted information.

Compare x and y. Replace the dearer by the cheaper **only in the basis
holding the dearer**. Both bases still exist and one more element is
common. Neither basis loses a member of any cheap prefix without
gaining one there. Repeat until they agree. Every differing label
is compared exactly once. The matching can depend on earlier answers.

For a sharp example take disjoint parallel pairs of rank one, with A
taking one end of each pair and B the other. On orders keeping the
pairs in fixed consecutive blocks, domination at the middle of every
block forces the cheaper endpoint. All 2^|A−B| choices are possible.

## A sufficient rank test for linear comparisons

Here is a concrete open target. Fix integers m ≥ 1 and k ≥ 0
and a constant δ > 0. On every minor M with n > 0 labels, find
m matroids Nⱼ on those labels satisfying the following conditions.

* Every independent set of Nⱼ is independent in M. Lower rank is fine.
* Each Nⱼ has an expected linear comparison solver with uniform constants.
  For a specific proposal try laminar matroids, with loops allowed.
* Along **every** maximal chain of subsets from empty to full, at
  least δn nonempty sets P satisfy

      r_M(P) − maxⱼ r_Nⱼ(P) ≤ k.                              (1)

One can choose a distribution over tuples instead, requiring the count
in expectation on each fixed chain. One can also spend expected O(n)
comparisons to choose the tuple and require the expected count just on
the actual order. All recursive calls need the guarantee on their own
inputs. For laminar proposals [linear preparation is necessary](STATIC_CATALOGUE.md)
in general. Whether it suffices is open.

**Theorem.** These conditions imply exact Las Vegas optimisation in
expected O(n) comparisons. No chain or good positions have to be
reported. The tuple may change on every minor.

Solve each Nⱼ and extend its optimum arbitrarily to a basis of M.
Greedy in Nⱼ fills every true prefix to its Nⱼ-rank. Merge the
extensions. The deficit dᵢ of the result at position i is thus at
most k wherever (1) holds, even if the witness j changes each time.

Perform k+2 rounds of [prefix repair](../repair/PREFIX_REPAIR.md),
including retirement. Track the original thresholds. After k+1 rounds
every initial deficit at most k+1 has vanished. If dᵢ ≤ k then
dᵢ₋₁ ≤ k+1. Consequently the label at i is retired by the next round.
Indeed a surviving insider has a cheaper exchange across the preceding
cut, and a surviving outsider has a dearer exchange across the following
cut. Both cuts are now saturated. Retired labels are certified and
can be contracted or deleted. In expectation at most (1−δ)n labels
remain. Repeat on that minor with fresh coins. Conditional geometric
decay pays for every round and implies almost sure termination.

This last argument works for **any** forecast with that many good
positions in expectation. It uses positions, even those at which the
rank stays constant. Compare the [posterior criterion](../prediction/OFFLINE_SURVIVAL.md)
and the [obstruction to bounded rounds](../lower-bounds/PREFIX_ROUNDS.md).
The extra freedom here is the pointwise choice of a different solver.

## Checking a proposal without weights

For a distribution of tuples put h(S) equal to the probability of (1)
at S. For a fixed tuple use its indicator. Compute

    F(∅) = 0,
    F(S) = h(S) + min_{x in S} F(S−x).

The last label of a chain proves by induction that F(E) is exactly
the worst expected count. A minimising chain gives an explicit bad
order. After a transcript restrict the recurrence to ideals, removing
only maximal labels. For a finite catalogue, maximising F(E) over
mixtures is a linear programme with the recurrence replaced by one
upper inequality for each permitted removal and F(∅) fixed. This is
an exponential unweighted test, appropriate to the comparison model.

A useful equivalent challenge for a fixed catalogue follows by finite
minimax. Against **every distribution of chains**, find just **one**
catalogue entry serving δn positions in expectation. This suffices for
a mixture of single entries against all chains. Conversely a mixture
of m-tuples meeting (1) yields a single random entry serving at least
δn/m positions by choosing a uniform member. Thus constant portfolios
alone do not improve the existential constant-fraction criterion.
Their merge helps when we need simultaneous guarantees.

## Larger families and a limitation

For a binary tree of proposals, charge an internal node the number of
labels whose membership varies among its descendant leaves. Every merge
preserves unanimous bits, so the sum of the charges bounds comparisons
in addition to producing the leaves. One may instead use the actual
sum of one-sided distances. The root dominates every leaf, so the same
proof applies to growing menus of linear total cost. For instance, a
balanced tree on L leaves differing only within a common set of s
labels costs at most (L−1)s. A menu of all bases would always work
mathematically, but has no such general cost bound.

Even two complementary bases can forbid reaching the optimum by these
merges, **even knowing all prices**. In rank two take A={a,b}, B={c,d},
where a and c are parallel and b,d are two further distinct directions
in the binary plane. Make b,d cheapest. Only a with c or b with d can
be exchanged symmetrically. The first comparison either commits to a
loser or discards a winner. The cut {b,d} was tight in neither input.

There is also a simple binary example in every even rank r ≥ 4.
Take A the unit vectors, and B the vectors vᵢ=e₁+eᵢ for i>1 together
with z=Σ_{i>1} eᵢ. Make e₁ and all vᵢ cheapest. They form a basis.
Since e₁=z+Σvᵢ and eᵢ=e₁+vᵢ, B spans and the only symmetric pairs
are e₁ with vᵢ and eᵢ with z. Indeed each vector must occur in the
other's expansion in the opposite basis. Again each pair has two
winners or two losers. This concerns the specified two inputs and
merge rule only. [Quarter replay](QUARTER_REPLAY.md) allows other moves.

## Formal scope

[PriceMerge.lean](../../LinearMatroid/PriceMerge.lean) proves existence of
the comparison tree, feasibility and simultaneous prefix domination
for integer bases of submodular caps. Its depth bound sums the positive
coordinate differences, equal to |A−B| for indicators. It also proves
the envelope for a tree of successful merges and the final adjacent
deficit arithmetic. The rank test, retirement algorithm, probabilistic
composition, examples and catalogue optimisation above are written proofs.
