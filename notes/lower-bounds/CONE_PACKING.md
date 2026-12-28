# One witness per disjoint successor set

Suppose we need to prove that a lot of labels z are cheaper than x.
One way is to find a cheap y already known to be at least as
expensive as each z. What if each **pair** of labels has such a y,
but no single y works for all of them?

**One shared preparation makes a single witness suffice.** It works
for every target, including families chosen after preparation. The
algorithm need not know which keys will be cheap or which pairs will
share witnesses. This gives a packing condition for partial answers
on arbitrary matroids.

## Two orders matter

Let P be reachability (including equality) in a transcript of m
comparisons on n ≥ 1 labels. We minimise in a strict order. In
expected O(n log₂(2+m/n)) further comparisons on each input, extend
P to Q with the following simultaneous guarantee.

For **any** set Y of labels, take any family of nonempty cones

    C(z) = {y in Y : z ≤ₚ y}.

Let ν be the maximum number of pairwise disjoint cones in the family.
There are at most ν labels q, each below or equal in Q to some member
of Y, such that every z is below or equal in Q to some q. In particular
if Y is the set of labels cheaper than x, all these q are cheap.
The reverse guarantee also holds by doing the preparation both ways.
Only the comparisons actually asked need to be stored.

For example take t labels zᵢ and one yᵢⱼ above each pair, with
just those incidences. Put them all before x in the actual order.
Each pair of cones intersects, yet under P every cheap witness
covers at most two z's. Even fractional cover costs at least t/2.
The transcript is linear in the number of labels. Take a circuit on
the z's and x, and make the y's coloops. A proof of rejection of x
must bring all the z's before x, so by [redirection](REDIRECT.md)
its length falls from at least t/2 to at most one. This illustrates
a parameter gap, not a hard optimisation instance.

## How to prepare without Y

Use [path halving](PATH_HALVING.md#what-the-search-needs), with
one extra kind of local comparison. Each pair z ≤ₚ y has a level
c(z,y). At level i we have two partial image maps A and B.

* If c(z,y) ≥ i, both A(z) and B(y) exist and lie between z and y
  in Q.
* Join original labels by undirected edges for pairs of level ≤ i.
  For vertices at distance at most four, learn comparisons between
  **any** two defined images, allowing A against B as well.

The mixed comparisons at most double the edge bound in the
[graph learning calculation](PATH_HALVING.md#paying-for-low-pairs).
The same geometric sum applies. When a comparison follows from
the reports of a comparison algorithm it also follows by reachability
in its actual transcript, since otherwise some extension reverses it.

## The local maximum

Fix Y and the family. Set h(z) to the **largest** c(z,y) on C(z).
For each z we construct q(z) covering every w with

    h(w) ≥ h(z)   and   C(w) ∩ C(z) nonempty.                 (1)

Work at level i = h(z). For each such w and shared y, nominate

* A(w) if c(w,y) ≤ i,
* B(y) if c(w,y) ≥ i.

At equality both are allowed. Each nominee is at least w and at
most some member of Y in Q. For A(w), use a contact attaining
h(w), which may be different from y. For B(y) use y itself.
The set is nonempty since w = z qualifies.

Every y used is one low edge from z. Every w contributing A(w)
is at most two low edges away via y. Hence the nominees are mutually
comparable by the local preparation. Their greatest member q(z)
satisfies (1) and is itself below a member of Y. This last property
is why the maximum is useful even when Y is hidden.

Process cones by increasing h. Take the next remaining cone z,
output q(z), and discard every remaining cone meeting C(z).
The selected original cones are disjoint. This proves the bound.
We use the construction as an existence proof when Y is unknown.

## Unions of d cones

A short proposed win may require **all** of d labels to be dearer
than x. One cheap witness refutes it if it lies above **any** of
them. Let each row be a nonempty union of at most d original cones
on Y, d ≥ 1. Let ν now pack disjoint **unions**. After the same
preparation there is a fractional cover of cost at most 2dν using
witnesses in the Q-downset of Y, with incidence given by Q. A
second shared preparation gives an integral cover of size ≤ 2d²ν.

Here are the details. Put nonnegative weights λ on the rows so
that each allowed witness covers weight at most one under Q.
For each row U, take the at most d representatives q(z) of its
nonempty constituent cones. Let N(U) be all rows hit by these
representatives. Their total weight is at most d. If original
unions U and V intersect, some two constituent cones intersect.
By (1) either V belongs to N(U) or U belongs to N(V). This also
covers self-intersections.

On any remaining subfamily with positive weights, the sum over
ordered intersecting pairs of λ(U)λ(V) is at most 2d times the
remaining weight, charging to the two directions above. Some row
therefore has intersecting neighbourhood of weight at most 2d.
Pack it and delete its neighbourhood. This proves Σ λ ≤ 2dν.
Finite LP duality gives the claimed fractional cover.

For the integral conclusion let Y' be the Q-downset of Y. In each
row choose a constituent with fractional cover mass at least 1/d
on its Q-cone in Y'. These chosen cones pack at most 2d²ν disjoint
members. Apply the one-cone theorem again to Q and Y'. Resulting
witnesses are still below members of Y in the final order. Jensen's
inequality for the logarithm keeps the same expected comparison
bound for any fixed number of preparations.

## Two applications to minimum bases

**Compressing circuits.** For each actual loser x let Y be its cheap
prefix. Take any circuit through x contained in Y+x. Use its other
members as z's, optionally dropping those already known cheaper.
If their cones in Y pack at most k disjoint members, x has a loss
certificate of length at most k after preparation. Compare the
representatives with x. The circuit now forces rejection. The dual
argument uses cocircuits for winners. Neither the circuit nor its
witnesses have to be found. [Short-proof search](PATH_HALVING.md)
therefore applies with constant k on both sides. For example, if on
each minor all but n/32 labels in expectation have such circuits or
cocircuits after an expected linear initial transcript, its approximate
answer with error allowance n/96 suffices for [exact repair](../repair/SQUARE_REPAIR.md).

**Recovering short wins despite long losses.** At each live x list
any sound feasible win claims of size ≤ d. At an actual loser form
one union per claim from the cones of its endpoints in the cheap
prefix. Each union is nonempty. If these unions pack at most k,
the fractional theorem supplies the [countertest distribution](FRACTIONAL_CLAIMS.md)
with parameter 2dk by normalisation. Drop claims made impossible by
the preparation and handle fixed answers directly. Empty families
need no tests. Thus for fixed d,k and ε > 0 we can miss at most εn
winners with true listed claims and include at most the number of
losers with packing greater than k, in the same expected comparison
bound. This uses just the first enrichment before fractional search.

In particular the obstruction here requires many claims with
**disjoint cheap successor sets**, stronger than disjoint cheap
endpoints. This conclusion needs no global bound on how many
downsets contain a label. Finding initial transcripts that force
small packings on enough labels for every matroid is still open.
With no comparisons, cones are singletons and large uniform circuits
show why this step needs work.

## Checks

[Lean](../../LinearMatroid/ConePacking.lean) proves the representative
lemma given the image and comparability conditions, and constructs
the disjoint packing with its cover from a sorted row list.
It also proves the weighted neighbourhood argument in integer form
as `unionPacking`. Clear denominators, replicate rows by their integer
weights and use k equal to d times the common denominator. Rational
weights suffice since the finite packing LP has rational data.
The preparation cost, LP duality step and applications are written
proofs. The
[random test](../../scripts/check_cone_packing.py) runs the path preparation on
simulated ranks, checks candidate comparability and coverage using
the learned order and allows arbitrary Y. It also tests extra B
candidates whenever defined on C(z), which remain below Y.

[Hidden prefix cuts](PREFIX_NET.md) restrict the obstruction to disjoint minimal cuts of intermediate size in the actual order.
