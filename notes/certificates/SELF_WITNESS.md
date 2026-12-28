# One outsider cannot be the sole suspect twice

[Three errors need at least three suspects](TWO_SUSPECTS.md).
The matching conjecture holds for every Hall test with at most two
neighbours, including the case of two singleton rows and their union.

Suppose a thousand predicted winners each have the same single
suspicious outsider. **At most one of those predictions is wrong.**
Here suspicion requires a possible exchange and a precedence forced
by the prediction on the *same* pair. There is no limit on either
list individually. Two batched minimum searches find all such groups.

The proof also gives a test for when we can match errors to distinct
suspects even if each row has many. This avoids the extra marking
term in [paired witnesses](MARKED_WITNESS.md) under an ordering
condition. Whether the matching always exists is open here.

## The graph

As in [exchange saturation](../exchanges/EXCHANGE_SATURATION.md), let P be known
comparisons, p a guessed extension with greedy minimum basis H, and
q the true extension with basis G. Use strict cheap-first orders.
Call H the rows and its complement Y the outsiders. Form F by closing
P and the fundamental exchange arcs of H transitively. The latter
are x → y whenever H−x+y is a basis, x in H and y in Y. The order p
respects F and every extension of F still gives H.

For x in H write

    A(x) = {y in Y : x,y are possible partners under P and y < x in q},
    N(x) = {y in A(x) : x F y}.

A [possible pair](../exchanges/SWAP_COMPONENTS.md) becomes parallel nonloops
after some legal prefix with both available. These public tests may
use exponential unweighted work. Only the comparison y < x is hidden.
An element of N(x) is called a hit. The transitive closure in F matters.

## A hit already inside the triggering prefix

Take any order t extending F. For every error x in H − G, scan the
labels cheaper than x in true order, visiting them in **t order**.
Stop at the first y that makes the scanned set span x. This is the
[red injection](../exchanges/EXCHANGE_SATURATION.md#two-legal-squares).
The triggers are distinct, y belongs to A(x), and x precedes y in t.

**Prefix lemma.** By the time the scan stops it has already visited
a member u of N(x), possibly y itself.

**Proof.** Take the whole t prefix through y, including labels skipped
by the scan. It is an F ideal containing x. Reorder just this prefix
by moving x and its strict F successors to the end, preserving relative
order within both parts. This is still an extension of F. The scan
still stops within this prefix since the same set of cheap labels
there spans x. In the new order its trigger u must follow x, by the
red lemma. The only such labels inside the prefix are F successors
of x. Hence u belongs to N(x). It was cheap enough to be visited
by the original scan too.

**Unique hit.** A row with no hits is correct. For a fixed outsider
u take all rows with N(x) = {u}. Choose t by moving u and all its F
successors to the very end of p. For every error in the group the
prefix lemma places the trigger at or after u. It is therefore u
itself or an F successor of u. As x F u, either case makes the trigger
a hit of x. The only choice is u, so injectivity permits just one
error in the entire group. Use a different order for each group.

## An expected linear algorithm

Take the minimum over all public candidates for N(x) in each row,
then repeat omitting that minimum. Compare both results with x,
ignoring missing entries. This costs expected O(n) comparisons by
[batched minima](../../THEORY.md#verification-and-sampling), including
the case of dense, overlapping candidate sets.

Keep all zero-hit rows. Of the one-hit groups keep exactly those
larger than k. Count one possible error per kept group. For penalty
k the guaranteed score |W| − k|W − G| is at least

    number of zero-hit rows + Σ_{u in Y} max(0, #{x : N(x) = {u}} − k).

For instance at k = 96, a linear expected value of this expression
after an expected linear preparation on every union of two disjoint
bases suffices by [noisy repair](NOISY.md). The search for a general
preparation remains open.

## Many hits and a cycle obstruction

For a set S of rows, write N(S) for the union of their hits.
Suppose we can add the following arcs to F without creating a cycle.

    y → u    whenever x in S, y in A(x) − N(x), u in N(x).

In any topological order t a trigger outside N(x) would have to
occur before every hit of x. This contradicts the prefix lemma.
Thus **the errors in S inject into their own hits**.

There is a more permissive test when we only want an error count.
Choose any set C of paid outsiders containing N(S). Add just

    y → u    whenever x in S, y in A(x) − C, u in N(x).          (1)

If acyclic, all triggers lie in C, so there are at most |C| errors.
Equivalently, start with C = N(S) and pay once per additional outsider
whose outgoing new arcs are removed until acyclic. Doing this separately
for every T ⊆ S with C = N(T) gives Hall's condition for the errors
in S. The topological order may depend on T. In particular when F
has no arcs between outsiders this always works, since every new arc
goes from outside C into C and no F path can lead back.

A failed Hall test therefore requires an alternating cycle. Each
step runs from a hit u through a **strict F path** to an outsider
y outside N(T), then by a new arc to the next hit. No step can
return directly to its own u. For the row x justifying y → u,
x F u F y would imply y in N(x). A cycle by itself does not prove
a Hall failure.

### How to use the test without learning all of A

For any constant d the same minimum searches give the exact N(x)
for rows of degree at most d, by requesting d+1 minima. Use all
public possible partners instead of A(x) in (1), omitting pairs
known not to reverse. This overestimate is safe. Optimise over
subsets, payments and partitions into groups by unweighted search.
The unique-hit groups remain available, since when testing one group
with C = {u} we may also omit all known nonhits with x F y.

For arbitrary degrees one can instead take a [comparison vertex
cover](PIVOT_DESCENT.md) of the hit graph with costs 1 on rows and k
on outsiders. For the uncovered rows S the selected outsiders C
contain N(S). In (1) use every possible candidate outside C and
every possible hit inside C. We may again drop candidates outside C
with x F y since those comparisons cannot reverse for uncovered x.
The resulting test and any extra payments require no comparisons.
If the test succeeds without extra payments, |H| minus the realised
cover cost lower bounds the score. Approximation in expectation
applies to the cover cost before any additional payments.

## A separation from marking

Use the binary family in [marked witnesses](MARKED_WITNESS.md#a-separation-even-for-the-simple-version)
with one change to the true order. To recap, the coordinate basis H
has two groups Eᵢ of 3a rows, two groups Dᵢ of a rows, and h₁,h₂.
The other basis consists of

* uᵢ, the sum of Eᵢ, and copies of all but the first row of each Eᵢ,
* a copy z_g of every g in Dᵢ,
* cᵢ = hᵢ + sum of Dᵢ + sum of the opposite E group.

The copies and sums recover both E and D groups, then c₁,c₂ recover
the two h rows. Require only uᵢ before each z_g with g in Dᵢ.
Guess H first. Use true order

    u₁,u₂ → all z → both D groups → both E groups → c₁,c₂ → E copies → h₁,h₂.

For x in Eᵢ the only hit is uᵢ. Indeed x can exchange with uᵢ after
all other rows of Eᵢ. Among cheaper outsiders, its only other F
successors are the z_g of its own group. In any legal prefix making
one of these available, uᵢ is present. Modulo uᵢ the Eᵢ coordinates
split off as a direct summand, since every column outside the group
projects to zero or uᵢ there. Thus x cannot exchange with that z_g.
The new test certifies at most two errors among 6a rows, tight since
the last row of each E group loses.

**The earlier bounds.** The dearest ancestors of z_g are now the
3a rows in Eᵢ, followed by g. For every such second witness and
every opposite e the pair passes the window test. Contract cᵢ, uᵢ
and all rows except e,g. The only weak successors of the second
witness in that prefix are itself and uᵢ, both forced before z_g.
This works for every tie order. The first-entry cover therefore
costs full rank at k ≥ 4. Assign three opposite rows and g to each
z_g (g exchanges after uᵢ), and assign hᵢ to cᵢ. These active edges
cover each row once with congestion at most four.

For the random marking theorem take any fixed positive marking
probability p₀ and penalty C ≥ 12. If L omits even one e, each of
the a opposite z_g costs at least 1−(1−p₀)^(3a) in B(L,R), regardless
of R. For sufficiently large a the penalty alone covers rank 8a+2.
If L contains every E row, each remaining row g or hᵢ outside both
deletions incurs a distinct full payment via its own compatible pair
at z_g or cᵢ respectively. Thus the previous minimum benchmark is
exactly rank for all sufficiently large a. This concerns its guarantee,
not every run, other choices of transcript, or hardness of the family.

## Verification

[Lean](../../LinearMatroid/SelfWitness.lean) proves the prefix lemma, the
injection given a suitable order, and the unique-hit error count
from rank axioms and the stated order-preservation hypotheses.
The graph criteria, cost bounds and family are written arguments.
[Finite checks](../../scripts/check_self_witness.py) enumerate legal squares and
test the prefix and Hall conclusions on small binary inputs.
