# A range of prices per label excludes repeated circuits

[Paths with a common cut](../sampling/PATH_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when a direct sum of t circuits of size k+1 is excluded
as a minor, for every fixed k. The dual exclusion alone also suffices.

[Thresholded filters](../sampling/STAR_FILTER.md) give deterministic linear comparisons for fixed parameters when both the circuit sum and its dual are excluded.

[Star gaps](../general/STAR_GAPS.md) improves the dependence on the number of excluded copies.

**Update.** [Closing components](../general/SEAL.md) gives a general
O(n (1 + log* n)²) expected comparison bound and a transfer for
excluded direct sums without line bounds.

Let Cₛ be the matroid of a single s-element circuit, U(s−1,s).
Fix k,t ≥ 1. Suppose M has no minor equal to the direct sum of
t copies of Cₖ₊₁. Then **expected linear comparisons suffice to
find a minimum basis of M**, on every weight order. The same holds
with all circuits replaced by cocircuits. The constants can depend
on k and t. Structural computation is free.

This extends [the price theorem for parallel pairs](PRICE_CHAIN.md).
For example one can exclude two triangles in direct sum while
permitting any number of independent parallel pairs. There is no
restriction on line length. We only exclude a particular *minor*.
Finding t disjoint circuits in the original ground set need not
give that minor.

Three ingredients are important.

* The price of an outsider can be anywhere in an interval if we
  tolerate k exceptional exchanges at that outsider.
* A directed graph with bounded independence number lets us choose
  one point per interval with only linearly many advice bits. The
  graph can have cycles.
* A [nomination step](../certificates/NOMINATION.md) handles the exceptional
  exchanges. Simply checking those comparisons at a guessed basis
  would be insufficient, since the guesses can be wrong.

## 1. Intervals with weak precedence constraints

A public directed graph has m vertices and no independent set of
size t. Ignore loops. At vertex i there is a hidden closed interval
[lᵢ,uᵢ] with integer endpoints from 0 through n. All we require is

    i → j  implies  lᵢ ≤ uⱼ.

There is a public menu of 2^O(n + m log₂(2t)) point assignments,
one of which hits every interval, for **each** permitted realisation.

To describe an assignment choose a vertex j of minimum right endpoint
among those left. Give j and all its remaining in-neighbours the
point uⱼ, remove them and repeat. This hits their intervals by the
two inequalities lᵢ ≤ uⱼ ≤ uᵢ. The points used in successive steps
are nondecreasing, so the list costs at most n + m + 1 bits by
stars and bars once the number of steps is given.

How expensive is j to name? If its current indegree is d, at most
(t−1)(2d+1) vertices have indegree at most d. In the graph they
induce, every induced subgraph has at most d times its size in
edges after forgetting directions, by counting the incoming arcs.
Thus some vertex has degree at most 2d. Greedily take such a vertex
and discard it and its neighbours until empty. This proves the bound
by independence. Send d in unary with a terminator, then j's index
in the low-indegree list. This costs O(d+1+log₂(2t)) bits and
removes d+1 vertices. The decoder needs only the graph.

## 2. A short price menu with exceptions

Use increasing strict weights. In this section B is the *true*
minimum basis and r(x) denotes position starting at one. Send B in
n bits. Let Nᵧ be the winners exchangeable with outsider y at B.
Select Tᵧ consisting of the min(k,|Nᵧ|) most expensive members of Nᵧ.

The whole tuple of sets Tᵧ costs O(n log₂(2k)) bits. Send the
multiplicity of each winner across them. The counts sum to at most
kn, so there are at most binom((k+1)n,n) possibilities. Among
assignments of the prescribed sizes from the prescribed
neighbourhoods, this one uniquely maximises the sum of ranks with
multiplicity. Any other assignment with those same counts would tie.
The decoder can therefore reconstruct the sets by unweighted search.

Use as vertices the outsiders with |Nᵧ| ≥ k. Put

    lᵧ = min r(Tᵧ),       uᵧ = max r(Tᵧ),
    i → j  if  i ≠ j and Tᵢ intersects Nⱼ.

A common label witnesses lᵢ ≤ uⱼ. An independent set of size t would
give exactly the forbidden minor. Indeed the selected k-sets are
then disjoint. Contract the basis outside their union and retain
those k-sets and their respective outsiders. Each surviving outsider
has as fundamental support precisely its selected k-set, since
exchanges are preserved on the retained endpoints. Thus each group
is a circuit of rank k. The union has rank kt because the retained
basis is independent and spans. Equality with the sum of group
ranks makes the restriction a direct sum.

Use Section 1 to describe a price p(y) in each interval and put
p(y)=0 at the other outsiders. For each insider b take the least
p(y) over y with b in Nᵧ outside Tᵧ, using n for an empty list.
Every exchange except the selected ones now satisfies

    r(b) ≤ p(b) ≤ p(y) < r(y).

Indeed the unselected neighbour is cheaper than every selected
one, and every neighbour precedes y. This is a menu with
log₂ L = O(n log₂(2kt)). It depends only on M,k,t.

## 3. Find a usable basis without knowing the true one

Run the insertion and chain probes of [the price algorithm](PRICE_CHAIN.md)
with error target η to be fixed below. Keep the partial order P
certified by the comparisons. At the true basis, apart from edges
incident to an exceptional set of expected size at most ηn, **all
exchanges other than the selected ones are certified in the right
direction**. This uses the edge statement of that proof before the
inversion matching. No promise is needed for the selected edges.

Search over bases A and exception sets Z, minimising |Z| subject
to this condition. For each outsider y outside Z, at most k of
its exchangeable insiders outside Z fail to be certified cheaper
than y by P. This counts both incomparable and known wrong pairs.
The true witness proves E|Z| ≤ ηn. The search uses no weights.
We now have a named basis and named exceptions, although the basis
itself might be far from optimal.

## 4. Suspend the bad columns first

If the corank is below n/8, solve the reversed dual by a recursive
half-sample, Karger filtering and a recursive solve of the survivors.
The expected sum of sizes is at most n/2 + 2(n/8) = 3n/4.

Otherwise use the reversed dual, whose basis E−A has size at least
n/8. Ignore its rows in Z. Initially suspend all outsiders of this
dual basis in Z, a set of size h₀ ≤ |Z|. Every remaining row has
at most k cheaper unsuspended alternatives, by Section 3.

Run k+1 [nomination rounds](../certificates/NOMINATION.md) on those rows. In round
i every row nominates the cheapest unsuspended member of its
fundamental cocircuit, including itself. Let wᵢ count distinct
nominees. Suspend all newly nominated outsiders for the next
round. Thus hᵢ₊₁ ≤ hᵢ+wᵢ and wₖ ≥ n/8−|Z| since all rows
nominate themselves by then. Set z = max(0, maxᵢ(wᵢ−3hᵢ)).
Induction gives

    wₖ ≤ 3hₖ + z ≤ 4^k (3h₀ + z),
    E z ≥ n/(8·4^k) − (3 + 4^(−k)) ηn.

Take η = 1/(64·4^k). Then E z ≥ n/(16·4^k).

When z is positive, use the maximising round. Keep one row for
each distinct nominee and provisionally contract all other basis
elements. With the suspended labels deleted the w nominees are
exactly the projected optimum, by their fundamental hyperplanes.
On restoring the h suspended labels only these w+h labels can win
in the projection. In the reversed dual of this core the rank is h.
Recursively solve a fair half-sample and filter. Every rejection
certifies a winner of the projection and hence of the current
problem in its working polarity. Contract only these certified
winners in the working problem and recurse on the remainder.

The expected child size sum is at most

    (w+h)/2 + n − (w+h) + 2h = n − z/2.

When z is zero use one fresh retry of size n. All children are
minors or duals of minors. Always return to the polarity excluding
the circuit sum before the next step, complementing the answer and
reversing order as appropriate. The expected size per generation
shrinks geometrically. Each node has expected Oₖ,ₜ(n) overhead
by batched set minima and the price probes. This proves the theorem.

## How little of the structure is needed?

In an arbitrary matroid after preliminary comparisons, it is enough
that **some δn outsiders** in one polarity admit the bounded
independence argument, for absolute δ > 0. Use as neighbourhoods
just the still incomparable exchanges at the true optimum. Require
the graph in Section 2 on these rows of degree at least k to have
independence number less than t. Low-degree rows qualify for free.
The property can be required only with constant probability if
the preparation is randomised.

Indeed send the polarity and row subset in n+1 bits. Use those
neighbourhoods throughout Section 2, setting irrelevant prices
arbitrarily. In Section 3 search over both polarities and just
⌈δn⌉ rows. Discard bad rows and start with the bad columns suspended.
With η = δ/(8·4^k), conditional on a successful preparation the
same proof gives E z ≥ δn/(2·4^k). This conditioning is on the
preparation only, before drawing the arrival order. The score z
is always nonnegative and the nominations are always sound. If
the number of available rows is too small, one may skip the
polarity. One may always retry if no positive score is found.
For the universal claim this preparation must be available with
uniform constants on all recursive inputs.

More generally, one can publicly split the neighbourhoods into
regions of total size O(n), counting both sides with multiplicity.
Assume each of the designated rows occurs in at most a fixed c
regions, which together cover its unresolved exchanges. Require
the same bounded independence locally. The designation can be
hidden, but the regions and possible incidences must be known.
Run the price search independently inside each region with local
ranks. Each region costs linearly in its size. Take the union of
exceptional sets, whose expected size can still be made ηn.
A remaining row now has at most ck uncertified alternatives, so
use ck in the nomination calculation. The local graphs do not
have to be matroid exchange graphs.

## Verification scope

[Lean](../../LinearMatroid/CircuitPrices.lean) proves the disjoint support
rank formula, the implication from an independent set to private
supports, the pivot inequalities, the low-indegree list bound and
the nomination recurrence with a nonempty initial suspension.
The combinatorial code, probabilistic arguments, identification
of the minor from its rank formula and assembly of the algorithm
remain written proofs. See also [the earlier price
proof](PRICE_CHAIN.md#checks-and-formal-scope) and
[nomination lemmas](../certificates/NOMINATION.md#formal-scope).

[The small-instance check](../../scripts/check_circuit_prices.py) enumerates
all orders of three six-element binary matroids and the Vámos
matroid for k = 1, 2, 3. It tests the counts, the interval choices
and rank formula, then runs the price searches and nominations
900 times. In 755 runs the candidate basis differed from the
true one. In 33 runs the minimum exception set was nonempty.
Projection and restoration are checked by direct greedy scans.
