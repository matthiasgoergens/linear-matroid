# Sublinear entropy and comparisons for a tower of buckets

[Hindsight cuts](HINDSIGHT_CUTS.md) extends the entropy bound to cuts chosen after the experiment and to separate orders in a prepared direct sum.

Suppose linear comparisons fail. Use the [paid critical prior](../prediction/PAID_DENSITY.md)
with fixed d≥2, game parameter j and mistake penalty K=16d+1.
Let G be the true minimum basis. Prepare an ordered grid of B≤n
buckets with unit comparison boundary tests for P=o(jn) expected
comparisons. Require

    a=max(1,ceil(log₂ B)),         A(a)=o(j³),

where A is the worst exact comparison rate through the size argument.
This allows a tower of twos of height j. As usual, comparisons are
the only charge. The algorithms can use the prior but never see G.

**Theorem.** After preparation, o(n) expected comparisons predict
every bucket address with o(n) expected mistakes. For equal-size
buckets with B=n^o(1), this includes preparation.

There is also an entropy statement. Replace by blanks the addresses
of labels in true slice components of size at most ja. The resulting
vector Y has **H(Y)=o(n) bits**, even before observing the preparation
transcript. The expected number of blanks is o(n).

The previous [sparse access argument](GRID_OMISSIONS.md) compared
only a vanishing fraction of the labels but still allowed a linear
number of comparisons. The mechanism here is different. A small
message describes the addresses **given the answer**. An experiment
that recovers almost all of them cannot have learned much about
the answer, and its remaining uncertainty also has a small code.

## 1. Few winners of low internal degree

Use the [omission theorem](GRID_OMISSIONS.md#1-little-mass-in-small-components)
with component size cutoff ja instead of a. One may pad the grid
indices with empty positions, or directly allow the larger cutoff
in the closing argument. The latter only needs room for each
closing date and A(ja)=o(j³). This holds since splitting by weight
medians down to size a gives A(ja) ≤ A(a)+O(log(2j)).
Thus the expected blank count is o(n), and after preparation
O(n) expected comparisons give verified addresses outside a
known set of m omissions, E m=o(n).

Direct the fundamental graph of G from winners to outsiders.
All edges point weakly forward in bucket order. Inside each bucket
the graph is the fundamental graph of the greedy slice, so the
components used for blanking are precisely the components of
the equal-address edges. For every fixed D the expected number
of winners with at most D equal-address neighbours is o(n).

To see this, use the verified addresses. Search over bases for
the largest set of addressed rows with at most D exchangeable
addressed outsiders per row **not certified dearer**. A strictly
larger verified address suffices to certify. At G all low-degree
winners except omissions qualify. The public search need not
recognise G. Write u for the number of rows found.

Apply [repeated nominations](../general/DENSE_SEAL.md#2-test-for-cheap-nominations)
in the primal only. Suspend all omitted outsiders of the chosen
basis. In each round every row nominates its cheapest unsuspended
element in its fundamental cocircuit, including the row itself.
The distinct nominees win after the suspensions. Suspend newly
nominated outsiders before the next round. Counting rounds from
zero, at round D all u rows nominate themselves. A row that has
nominated itself continues doing so, and otherwise loses at least
one of its at most D eligible competitors each round.

Let hᵢ count suspensions before round i, wᵢ distinct nominees, and
z=max(0,maxᵢ(wᵢ−K hᵢ)). At most hᵢ nominees fail on reinstatement.
Since hᵢ₊₁ ≤ hᵢ+wᵢ and h₀≤m,

    u = w_D ≤ (K+1)^D (K m+z).

Reporting the best round or abstaining has paid score at least z.
Even direct scans of the eligible lists cost O_D(n) comparisons.
The [paid obstruction](../prediction/PAID_DENSITY.md#where-the-new-endpoint-comes-from)
gives E z=o(n), proving the claim. We did not require low-degree
**losers** to be scarce.

## 2. Describe Y given G

Discard blank components for this description. Send their vertex
mask. Select a set S of remaining outsiders hitting every remaining
winner by an equal-address edge. We can have E |S|=o(n). Indeed
sample outsiders at rate 1/√D and add a neighbour per missed winner.
The expected size is at most n/√D + n exp(−√D) plus the expected
low-degree count. Each remaining winner has an internal neighbour.
Minimise size, take a limsup for fixed D and let D grow.

Within each retained component all vertices are at distance at
most two from S. Assign each to a nearest centre in S. The graph
of adjacent regions is connected. For each edge of a spanning tree
of regions join its centres by a path of length at most five. Thus
we can connect the selected outsiders inside every component using
at most 5|S| vertices altogether. Single-centre components require
only that centre. This is the one-sided version of
[connected domination](../general/DENSE_SEAL.md#3-a-short-code-when-the-test-fails).

Send the selected vertex mask including the connecting paths, and
degrees of a spanning tree on the selected vertices of each retained
component. Decode any acyclic realisation in the known fundamental
graph on those vertices. The sum of target address minus source
address is fixed by the degrees, originally zero, with every term
nonnegative. Thus no decoded edge crosses buckets. It cannot cross
components inside a bucket either. Acyclicity and the total edge
count force one tree per retained component. Send the address of
each tree in canonical order. This uses at most na/(ja)=n/j bits.

Every nonblank winner now takes the **minimum** address among
adjacent selected outsiders. Every nonblank outsider takes the
**maximum** among adjacent nonblank winners. Both rules have a
witness of equality and the other edges point forward.

A random mask of expected size o(n) has entropy o(n) by subadditivity
and concavity of binary entropy. The tree degrees use O(|S|) bits
in unary, including terminators. Hence H(Y | G)=o(n). This does
not by itself justify using this code in a comparison algorithm.

## 3. Remove the conditioning

Let T include preparation and the O(n) address search from section 1,
including their coins. By the [information bound](../prediction/CRITICAL_DENSITY.md#a-single-prior-resisting-every-cheap-experiment)
retained in the paid construction,

    I(G;T) ≤ (P+O(n))/j = o(n).

Also H(Y | T)=o(n). Send the blank mask and apply the
[hole code](SPAN_GRID.md#2-coding-the-times-using-only-holes) to
the m missing addresses. Here are the details for this partial
output. Send the intersection of a bucket-optimal basis with the
holes. Complete it by minimising the sum of the known addresses,
keeping that intersection fixed. The result is bucket-optimal even
though the decoder does not know the missing contribution. Its
fundamental graph induces the same slice components inside buckets.

Send degrees of a spanning forest of equal-address edges on the
nonblank holes only. Recover its components by the same degree
argument. Mark one hole per component that has a same-bucket
known neighbour, choosing one with such a neighbour. Its address
is the minimum among known neighbours for a basis vertex and
the maximum for an outsider. Every unmarked component is an entire
nonblank slice component of holes, so there are at most m/(ja).
Sending those dates costs at most m/j bits. The whole residual
code after the blank mask uses O(m) bits.

Consequently

    H(Y) = H(Y | T) + I(Y;T)
         ≤ H(Y | T) + I(G;T) + H(Y | G) = o(n).

The linear search T is a proof device. It is never run in the
following predictor.

## 4. Spend only the entropy

After grid preparation keep the full posterior. For a label with
blank probability at least 1/2, guess arbitrarily. Otherwise use
the conditional distribution given nonblank. If one address has
mass at least 1−δ, guess it. Otherwise split at a boundary on
one side of a median atom so both sides have mass at least δ/2.
This is possible since the atom has mass at most 1−δ. Query that
boundary, update and repeat.

Given nonblank the result is a function of Y and has entropy at
least δ bits for 0<δ≤1/2. The conditional mutual information about
Y is therefore at least δ/2 per comparison, since the blank flag
itself is a function of Y. By the chain rule the expected number
of comparisons is at most 2H(Y)/δ. At stopping, errors are at most
δn plus twice the expected blank count in expectation. Take δ
tending to zero slowly. This proves the claimed sublinear costs.

For equal-size buckets with B=n^o(1) use the
[independent empirical grid](GRID_PINS.md#growing-grids-on-the-paid-critical-prior)
on ceil(√n) labels. Preparation costs o(n) and boundary rounding
changes o(n) expected addresses. The entropy assertion above is
for the prepared grid. No entropy bound for the unblanked addresses
of all small components is needed.

The theorem concerns the hypothetical paid distributions. It does
not turn approximate addresses into exact local comparisons or
show that the comparison costs over repeated grids are summable.

[Lean](../../LinearMatroid/SparseAddresses.lean) verifies the
one-sided decoding uniqueness, nomination recurrence, threshold
split and information-budget arithmetic. [Forest recovery](../../LinearMatroid/SealForest.lean)
is already formalised. The information-theoretic and asymptotic
arguments are written proofs. Run `python3 -B tools/check_sparse_addresses.py`
to check both address rules over all 3-by-3 bipartite graphs and
all monotone three-bucket assignments with all admissible centre sets.
