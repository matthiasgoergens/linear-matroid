# A sparse exchange graph must learn where to look

[Stars of a simplex](../exchanges/STAR_PARTNERS.md) make the binary switches symmetric across all candidate bases and attain a general counting bound.

[Switch prices](SWITCH_PRICES.md) gives deterministic discovery in O(log log n) comparisons and a sharp price menu bound.

For transversal matroids, a fixed graph of comparison candidates
may need Ω(n log n) edges just to capture a constant fraction of
the disagreements between two orders. This holds for **arbitrary
inversion pairs**, even without requiring exchangeability. Yet on
the same hard family O(log log n) expected comparisons identify the
entire relevant matching, and a linear scan finishes.

This is a limitation of a static [adaptive balls interface](../adaptive-tests/ADAPTIVE_BALLS.md#the-interface).
It does not lower bound the comparison complexity of optimisation.

## A family of large induced matchings

Take a universe of 2k+1 coordinates. Make one job per k-set A,
with a private fallback b_A. Each real item x_B is indexed by a
k-set B and eligible at the jobs disjoint from B. There are N
labels on each shore and n = 2N overall. For each coordinate i
restrict both shores to sets avoiding i. The induced graph is a
perfect matching of size s = binom(2k,k) > N/2, since B must be
the complement of A within the other 2k coordinates. Every edge
belongs to exactly one such matching, given by its missing coordinate.

Put the unaffected private items first. Then list the s pairs for i
in any permutation, each private first. Put unaffected real items
last. Form the rival order by flipping every listed pair in place.
After the initial private items occupy their jobs, every remaining
pair has just one job available to it and different pairs use
different jobs. The initial order therefore takes the all-private
basis, and the rival takes precisely the indicated switches.

These adjacent flips are the **only** inversions. A public graph
covering even αs of them on every pair of orders, for fixed α > 0,
needs αs(2k+1) edges since the matchings are disjoint. This is
Ω(n log n). The same bound holds in expectation for a random
graph chosen independently of the orders. Even the first basis
is identical throughout. If requiring genuine exchanges at that
basis one can also use a single first order with all privates
first, since the induced exchange graph on each disagreement
set forces the same pairs.

## Fixed groups with menus do not suffice either

Consider augmenting a graph of o(n log n) edges with a constant
number of fixed partitions into groups. For each partition allow
a public menu of exp(O(n)) joint directed relations, one record
chosen in hindsight. A record can claim any subset of the pairs
within each group for which the retained private-to-real rectangle
contains the claimed edges, has all its edges true in the first
order, and has induced matching number at most t. Chords are
allowed, but one cannot erase individual chords. This even permits
the [hindsight rectangle](../general/HIDDEN_SCOPES.md) convention.
Assume the groups and menus are fixed before seeing comparisons.

For any desired constant fraction α, set K = c log n with c small
enough in terms of α and the number of partitions. The groups
of size at most K contain O(nK) pairs altogether. Averaging over
coordinates, choose i where the sparse graph and those small groups
together cover fewer than αs/2 matching edges. Uniformly permute
the s pairs. If the desired total is reached, in some one partition
a record must retain ℓ = Ω(n) matched pairs inside large groups.

Fix the partition, record and chosen pairs. In a group with ℓ_j
pairs, each off-diagonal chord forces the order of its two pairs.
A cycle is impossible. Otherwise the resulting precedence order
has width ≤ t, since an antichain gives an induced matching.
There are at most t^ℓ_j linear extensions by choosing successive
minimal elements. Relative permutations on disjoint groups are
independent, so the probability is at most

    ∏ t^ℓ_j / ℓ_j! ≤ (e t n / (K ℓ))^ℓ,

using the factorial lower bound and convexity over at most n/K
groups. There are only exp(O(n)) choices including subsets of
pairs. For t = o(log n) the union bound tends to zero. Thus even
this extra static mechanism fails. The argument allows arbitrary
other truthful edges in the records and needs no restriction on
their description individually. It does not cover groups chosen
using the hidden order.

## A cheap adaptive discovery step

Allow arbitrary within-pair flips, with the surrounding order as
above. Repeatedly choose a uniform private item and an independent
uniform real item. If the real one is earlier, both must be in
the middle block. Delete every coordinate in their union from
the possible missing coordinates. This never deletes the true i.

For any j ≠ i, conditional on both items lying in the block, at
least s(s−1)/2 of the s² choices are inversions, just by choosing
the real item from an earlier pair. Only s²/4 choices have both
sets avoiding j. For s ≥ 4 the probability of an inversion
eliminating j is therefore at least (s/N)²/8 ≥ 1/32. A union
bound over the 2k false choices and a geometric tail give expected
O(log k) = O(log log n) comparisons until only i remains. Compare
the s pairs directly. Small cases can be sorted.

For an always correct algorithm outside the promise, cap discovery
at n comparisons, verify the proposed basis by the exchange test
and [first inversion search](../batches/FIRST_ERRORS.md), and sort
on failure. On the promise, timeout probability is exponentially
small for large n. [Shortlists](../certificates/SWITCH_LISTS.md)
give another linear solution covering all orders whose changed
submatrix is an induced matching, without needing this arrangement.

[Lean](../../LinearMatroid/SwitchLists.lean) checks forced complements
and the arithmetic of discovery. The counting arguments are written.
