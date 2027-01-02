# How many different price lists does one basis need?

[Many blocks](SWITCH_ADVICE.md) require linear extra advice or linear preliminary comparisons, even on simple connected binary matroids.

For the [fractional overlap condition](../exchanges/POSTERIOR_ROWS.md#two-applications),
the optimum basis can be too little information to specify even
one side of the product. On a transversal family **Θ(log log n)
extra bits are necessary and sufficient** for linear budgets.
The other side may use the entire order. This also gives a simple
deterministic discovery algorithm on the promise.

## The inputs

Use the [disjoint switches](DISJOINT_SWITCHES.md) with 2k+1
coordinates. For each k-set A there is a job with private item
b_A. Real item x_B can fill any job disjoint from B. A set is
independent if its items can be assigned distinct eligible jobs.
There are N = binom(2k+1,k) jobs and n = 2N labels.

Choose a hidden coordinate i. First come all private items with
i in A. Then come the pairs

    b_A, x_B     where A and B partition the coordinates other than i.

They are consecutive in either orientation, in arbitrary pair order.
Last come the real items containing i. The first items take their
jobs. Each real item in the middle has just its paired job left
as a possibility, even allowing reassignment of the private items.
The first of each pair wins. There are s = binom(2k,k) > n/4
pairs. The edge sets Mᵢ of these matchings are disjoint since each
edge identifies its missing coordinate.

## A menu lower bound

Suppose for every two promised orders p,q we have

    |G(p) − G(q)| ≤ d(p) + Σₑ uₑ(q) vₑ(p) [p,q disagree on comparison e],

where all weights are nonnegative, both lists have sum at most Cn
for fixed C ≥ 1, and d(p) ≤ s/4. For each basis allow a menu of
L vectors v from which p may choose freely. No menu restriction
on u is needed.

For each i fix a private-first order pᵢ within the pairs. All these
orders give the same all-private basis. Put c = s/(4Cn). Flip
precisely the pairs on which the chosen v(pᵢ) is below c, leaving
everything else untouched. If t pairs were flipped, the new q has
distance t and **only those t comparisons changed**. Consequently

    t ≤ s/4 + c Cn = s/2.

At least s/2 edges of Mᵢ cost at least c in the selected list.
Sum the L vectors for this one basis pointwise. By disjointness,

    L Cn ≥ (2k+1) s c / 2,     hence L ≥ (2k+1)/(128 C²).

Since k = Θ(log n), naming the list costs at least log₂ log₂ n
minus a constant. Interchanging the two input roles gives the same
lower bound on a menu for u alone under the same uniform slack.
For one list the calculation more generally gives a lower bound
(2k+1)s²/8 on the product of the two maximum budgets, even if
neither is specified in advance.

## Deterministic discovery

Compare b_A with b_B for disjoint k-sets. If i belongs to A then
b_A must come first, and symmetrically for B. So discard every
coordinate in the later item's set. After one comparison at most
k+1 candidates remain. Split them as evenly as possible into two
parts and extend those parts to disjoint k-sets with eliminated
coordinates. This is possible since we need exactly one fewer
filler than the number eliminated. Repeat until one candidate
remains. At most 1 + ⌈log₂(k+1)⌉ comparisons suffice, even with
all orientations and permutations adversarial. Now compare the s
pairs for an exact solution. The discovery bound itself is optimal
up to an additive constant by the number of possible coordinates.

## Matching upper bound on menu size

Fix the preceding decision tree publicly. For each coordinate i
the first answer can go either way only if i is the single omitted
coordinate. Thereafter each comparison is determined by i. So
there are at most 2(2k+1) paths over all orders. For an order
give **both** vectors weight √n on each discovery comparison on
its path and weight one on each edge of Mᵢ. Use zero elsewhere.
Total weight is at most s + √n (1 + ⌈log₂(k+1)⌉) = O(n).

Two different paths share a comparison at their first divergence
and disagree there, paying n. On the same path the coordinate is
the same and every changed winner is paid for by the corresponding
pair. This proves the product inequality with zero slack using
only O(log n) lists, even across all bases.

The obstruction concerns a single simultaneous representation.
After the discovery comparisons the public transcript itself
identifies the matching. It would be wrong to charge this lower
bound anew to each stage of an adaptive algorithm.

[SwitchPrices.lean](../../LinearMatroid/SwitchPrices.lean) proves
the light-subset argument with integer-scaled costs and the sum
over a list of matchings with a combined budget. The construction
of the orders, disjointness, discovery tree and upper bound are
written proofs.
