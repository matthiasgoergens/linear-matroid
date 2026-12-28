# Pairing labels before seeing any weights

[One distribution on pairs](UNIVERSAL_PAIRS.md) matches, for example, 99% of two
disjoint bases while charging every rank slack O(√log n). It also removes
the inverse-separation logarithm from the fractional prediction bound.

**[Rank forecasts](../pivots/PREFIX_FORECAST.md)** handle many pivots when
the independent rounding loss and pivot slacks are both small.

Here is a partial answer to the paired sampling question. We want
**one graph**, chosen from the unweighted matroid, whose edges rarely
cross any nearly tight rank constraint. Its mass is guaranteed by the
failure of independent rounding. The proof works without a representation.

Let p be any mixture of basis indicators. Set

    f(A) = r(A) − p(A),      D = r(E) − E r(R),

where R includes the labels independently at their respective rates
p_x. Equivalently D is expected nullity, since E|R| = r(E).
For two supplied complementary bases take all p_x = 1/2.

**Theorem.** There are nonnegative directed edge weights w_xy, x ≠ y,
with

    ∑ w_xy ≥ D,
    degree(x) ≤ 2p_x(1−p_x) ≤ 1/2,     counting both directions,
    w(A,E−A) ≤ f(A),     w(E−A,A) ≤ f(A)    for every A.

In particular **both directions** pay the slack on the cheaper side
even if the opposite slack is huge. One can find weights by a finite
linear program for rational p. All of this precedes weight comparisons.

### Paired design

Let a random mask A have expected slack s. For any t > 0, discard
edges whose endpoints have separation probability greater than t.
At most 2s/t mass disappears. Greedily take a maximal matching of the
remaining positive edges, forgetting directions. Each chosen edge
accounts for at most one unit of incident mass. We get at least

    D − 2s/t

disjoint pairs, **each** separated with probability at most t.
Equivalently, if every pair is separated with probability at least t,
then D ≤ 2s/t. This fractional test has no logarithm in the number
of masks. Unlike [additive refinement](../cuts/ZERO_FIRST.md), it controls
the loss from independent sampling, not the worst basis distance.

For the [two-basis prefix problem](../pivots/FLAT_PREFIX.md), pick a uniform
prefix length from 1 through n. For each fixed admissible input,

    ∑ w_xy |position(x) − position(y)| ≤ ε n².

This follows by summing both directions over every prefix. The same
graph works for **all** the inputs. Under any prior on them we may
choose a fixed matching of size at least D − εn/t whose individual
expected gaps are at most tn. Even without a prior, process edges in
a fixed order and accept each with probability w_xy if its endpoints
are free, using independent coins. For an edge of weight w the total
weight of earlier incident edges is at most 1−2w, and all individual
weights are at most 1/2. The probability none of their coins fires
is at least 1/4 (use 1−z ≥ 4^(−z) on [0,1/2]). Thus the matching has
expected size at least D/4 and expected total gap at most ε n².

For a hard prior as in [hard splits](HARD_SPLITS.md), take p equal
to the true winner marginals. A uniform random prefix has expected
slack o(n). Indeed its rank equals the actual winner count there, and
revealing the prefix by linear selection moves the marginals by o(n)
in expected total absolute change. Thus either independent rounding
has sublinear expected loss or, along a subsequence with D = Ω(n),
there are linearly many public disjoint pairs of expected gap o(n).
The choices may use the prior. In particular even if every individual
position is spread over the entire order, the differences need not be.

## Proof by resampling synthetic priorities

Give every label an independent uniform key U_x in [0,1]. Run greedy
in decreasing order of U_x + a_x, using deterministic offsets chosen
so that the output basis B has marginals p. For boundary p it suffices
to approach these marginals. Here is a short calibration argument.
Minimise over real vectors a the function

    E max_basis H ∑_{x∈H} (U_x+a_x) − p·a + η ‖a‖².

The first two terms together are nonnegative by testing a mixture
with marginals p. For η > 0 a minimiser exists and η‖a‖² ≤ n by
testing zero. Ties occur with probability zero. Bounded difference
quotients give the derivative in coordinate x as
Pr[x∈B] − p_x + 2ηa_x, hence the marginals tend to p as η decreases
to zero. Prove the inequalities for the achieved marginals, then
take a convergent subsequence of the bounded graphs. The expected
rank of an independent sample is a polynomial in the rates.

Write b_x for the winner bit, and define

    h_x(S) = Pr[b_x goes from 0 to 1 upon redrawing the keys in S]
           = E Var(b_x | keys outside S).

This is monotone submodular and zero at the empty set. For example,
expand b_x into orthogonal product components indexed by sets J.
They can be obtained by applying the averaging operator in every
coordinate outside J and identity minus averaging in every coordinate
in J. These commuting projections sum to the identity and distinct
products are orthogonal. Conditioning on the keys outside S drops
exactly the components touching S. Thus h_x is the coverage function
with weights their squared norms.

For each x order the **other** labels arbitrarily. Give x → y the
increment of h_x when y is reached, starting from the empty set.
By diminishing returns, for every T the mass routed from x to T is
at most h_x(T). Total outgoing mass equals h_x(E−{x}).

**Cuts.** Redraw the outside of A. Any new winner inside A must
belong to the unchanged greedy answer on the restriction to A.
This contains all old inside winners too. Thus the expected number
of gains is at most r(A)−p(A). Sum the row bounds over x in A.
For the reverse direction redraw A. The winners outside A always
contain the fixed greedy answer after contracting A, of size
r(E)−r(A). Thus the expected number of losses outside is at most
p(E−A)−r(E)+r(A) = f(A). Expected gains equal expected losses.
This is the same argument in the reversed dual.

**Degrees.** Outgoing mass is at most Var(b_x). Redrawing only U_x
can change the basis by at most one exchange, involving x. Indeed
moving x earlier cannot admit any other label and moving it later
cannot exclude any other label. So the total gain probability on
other labels is the loss probability at x, at most Var(b_x).
This bounds incoming mass by the singleton row inequalities.

**Total.** Couple R by taking x when U_x ≥ 1−p_x. For fixed other
keys, greedy takes x on an upper interval of length T, with E T = p_x.
The probability of disagreement with R at x is E|T−p_x|, at most
E|T−T'| for an independent copy T'. The latter is exactly twice
h_x(E−{x}), by using the same own key for both completions. Sum
over x and divide by two. Since E|R| = |B| and B ∩ R is independent,

    D ≤ E |B−R| = E |B △ R|/2 ≤ ∑ w_xy.

### Prescribed blocks instead of singletons

Omit the entire block of x from its routing order. The identical
degree and cut bounds hold and all edges go between blocks. For
each block independently draw a copy of the synthetic basis law
and keep its intersection with that block. Let Z be the union.
The mass is at least r(E)−E r(Z). Couple a single global B to Z
by retaining each block's keys and independently redrawing all its
outside keys with private fresh randomness for that block. The
results across blocks are independent. The expected number of
changes from 0 to 1 is exactly the routed mass. For limiting
marginals take a joint subsequential limit of the basis law and graph.
The law in this statement is the calibrated law, not an arbitrary
law of the same marginals.

## Scope

A small gap need not imply a feasible exchange. Even inside a direct
sum of large uniform blocks the labels of each block can be consecutive
without the comparison of a fixed pair deciding either membership.
Conversely, for the balanced uniform matroid D is only of order √n.
The theorem does not settle the small-D case or prove that nearby
pairs can be used to discover a constant fraction of the optimum.

[Lean](../../LinearMatroid/SlackGraph.lean) proves the simultaneous routing
inequalities for a monotone submodular resampling score and some
local algebra. Calibration, the probability identities and matroid
applications are written proofs. [Exact tests](../../scripts/check_slack_graph.py)
use independent two-valued priorities and their actual marginals,
checking every cut on 200 binary and Vámos instances.
