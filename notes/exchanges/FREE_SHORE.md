# Two extreme orders outside a vertex cover

[Sampling a larger change cover](../general/ANCHOR_COVER.md) removes the height term. Insisting on the original cover until a final batch can force sorting even for median selection.

[Covering signed changes](../general/CHANGE_COVER.md) reduces two greedy runs to comparisons within a cover of size m and at most 2m final comparisons to outside labels.

[A projected solve](PROJECTED_SHORE.md) removes the set extrema term
when W also meets every Hasse edge, including when C is an antichain.

Suppose the comparisons so far leave a set C in which no pair can
exchange. Its members may all be incomparable. We can settle all
but m of them **without comparing any of them**, where m is the
number of remaining labels outside C.

**Theorem (written proof).** Given a matroid on n labels with a
public comparison order P, let W be any vertex cover of its
[possible-exchange graph](SWAP_COMPONENTS.md). Write C = E−W,
m = |W|, H(m) = 1 + log* m and L(m) = H(m) log₂(2H(m)).
Exact minimum basis takes expected

    O(m log₂(2+n/m) + m L(m))

additional comparisons on each order for m > 0. For m = 0 use
any extension. Unweighted work is free. Taking a minimum vertex
cover is permitted. In particular m = O(n/L(n)) suffices for
linear comparisons. The [single prediction bound](../repair/SAMPLE_POTENTIAL.md)
applied to an arbitrary extension alone would incur an extra
logarithm on the error term in this regime.

This replaces a sorted chain by a set with no possible internal
exchange, paying an extra set extrema term. For a chain use the
[chain bound](../batches/FREE_CHAIN.md) directly. For a less
ordered example take the uniform rank-r matroid on m core labels
and one extra label c_S for each (r−1)-subset S of the core.
Require every member of S to precede c_S. Distinct extras cannot
exchange since their combined prerequisites already have rank r.
Yet every extra can win or lose and the extras form an antichain.
Use 2 ≤ r ≤ m. This illustrates the hypothesis, with no claim
that the bound is sharp for uniform matroids.

## The two solves

Call the actual order q. Make two orders a,b keeping the true
relative order on W. In a put each x of C immediately after its
last P-predecessor in W, defaulting to the front. In b put x
immediately before its first P-successor in W, defaulting to the
end. Break ties among C by a public extension of P. Predecessor
sets grow and successor sets shrink along P, so both orders are
legal. For x in C its three strict prefixes satisfy

    a(x) ∩ W ⊆ q(x) ∩ W ⊆ b(x) ∩ W.

Write A,G,B for the respective greedy bases. Then

    B ∩ C ⊆ G ∩ C ⊆ A ∩ C,         |(A−B) ∩ C| ≤ m.

Indeed a winner x of q missing from a has a reversed possible
exchange to an earlier winner of a by the
[dot matching](EXCHANGE_COVER.md). For x in C this partner must be
in W, contradicting the first inclusion of prefixes. Apply the
same argument to q,b. The size bound follows by rank conservation
or the same matching. Contract B ∩ C and delete C−A. Solve the
remaining minor on at most 2m labels with the
[ordinary algorithm](../general/FUTURE_TREES.md). This is the first
step that needs any comparisons with C.

**How to find A and B.** Two [set extrema batches](../../THEORY.md#verification-and-sampling)
on W give the owners of all C labels at expected cost
O(m log₂(2+n/m)). No sorting is involved. Each artificial order
uses m owner keys and at most one sentinel, with public within-key
ties. Guess the basis from any public extension of P. It misses
at most m winners of either artificial order: the disjoint reversed
possible exchanges all touch W. Sum the guess within each owner
packet. Total absolute count error is at most 2m by the triangle
inequality. Thus [count repair](../repair/ROOT_REPAIR.md) on m+1
keys recovers the full canonical basis in expected O(m L(m))
comparisons, independently of the packet sizes. The bound is uniform
conditional on the chosen owner map. Treat sentinel comparisons
as free. This proves the theorem.

## A version with integer increments

Take an integer submodular function on the ideals of P. Define an
edge by a strict legal diminishing-return square. Let W meet all
edges. For w in W let d_w be the range (maximum minus minimum)
of its marginal over legal contexts, and set R = Σ_{w in W} d_w.
Then the same two solves give exact greedy increments in expected

    O(m log₂(2+n/m) + m + R L(max(1,R)))

comparisons. Keys of C may have arbitrarily large ranges. For
example W may consist entirely of singletons in a grouped matroid,
while the C keys have arbitrarily many copies. Use zero comparisons
when W is empty.

Here is the accounting. In two extensions p,q let p(x),q(y) denote
strict prefixes. For x in C, grow p(x) to p(x) ∪ q(x) by scanning
q(x) in q order. A strict drop in x at a new label y occurs on the
legal square with background p(x) ∪ q(y). Thus y belongs to W.
This proves the same monotonicity in the W prefix as before. In
particular the two endpoint answers bound every true C coordinate,
and the sum of the widths of these intervals is at most R by
telescoping the total increment over E.

Write u,v for the vectors on p,q. The positive part of u_x−v_x is
at most the sum of the drops just described. For fixed y in W
each charged drop equals the drop in y when adding x over
q(y) ∪ p(x), by the square identity. These are distinct steps of
the single scan from q(y) to q(y) ∪ p(y) in p order. They cost at
most v_y−min_y. The positive part of u_y−v_y costs at most
max_y−v_y. Adding gives

    Σ_x max(0, u_x−v_x) ≤ R,          ‖u−v‖₁ ≤ 2R.

Use [symmetric copies on ideals](../batches/COUNT_COVER.md#optimising-the-helper)
after subtracting the modular vector of minimum marginals. All
artificial prefixes are legal after expanding ties. Each owner
forecast therefore has total absolute error at most 2R. Recover
the packet counts and hence each canonical copy decision in
O(m + L(m)√(mR)) expected comparisons. Here one may assume
m ≤ R by moving all zero-range keys from W to C at the outset:
none touches a strict square. This only decreases the set extrema
bound, since m log₂(2+n/m) increases with m.

Finally take the full comparison transcript. The endpoint bounds
hold on every extension because replay gives the same two answers.
Thus the remaining legal ranges sum to at most 2R across W and C
together. Rebuild symmetric copies using these new ranges. Solving
an ordinary matroid on at most 2R copies now suffices. If R = 0
there is nothing to solve.

## Verification boundary

[FreeShore.lean](../../LinearMatroid/FreeShore.lean) proves the
reversed witness, monotonicity, fixed decisions, distance and
ambiguity bounds for matroid ranks given the order conditions.
The owner construction, comparison accounting and integer extension
are written proofs. The [finite check](../../scripts/check_free_shore.py)
enumerates every cover and legal order on 40 seeded five-key
tables, including truncated modular sums. It checks 24,116 pairs of
extreme orders with 1,031 positive cases of equality in the range
bound. It does not test the internal count-repair algorithm.
