# A price per certified decision on the hardest priors

**Update.** [Two choices per round](../certificates/SECOND_CHOICE.md) allow the
factor 36^d below to be replaced by 2 · 71^⌊d/2⌋, adjusting the
absolute constant K. Take the smaller of the two factors.

The [forward degree bound](../rivals/FORWARD_DEGREE.md) used an entropy
deficit. Here we remove that hypothesis completely on the
[record priors](../rivals/HARD_SPLITS.md). The price is exponential dependence
on the degree threshold. We also get a short description of the
hidden closing blocks conditional on the basis.

Fix a size ceiling N and the maximiser of D/W in HARD_SPLITS.
Write n for its size and R for that maximum, assumed positive.
If the universal linear comparison conjecture fails then R tends
to infinity. All claims through (3) are finite inequalities.

## Exact decisions pay their own way

On this prior any algorithm making C expected comparisons and
certifying f labels in expectation satisfies

    R f ≤ C.                                                   (1)

It may mix winners and losers and use private randomness. Require
its fixings to be correct on every order. It need not return a
residual instance or even use the decisions it discovers.

**Proof.** Condition on the full history of this experiment.
Contract its winners and delete its losers. The answer on the
remaining m labels is precisely the restriction of G. Solve this
conditional problem at its optimal distributional cost, at most
R times its conditional potential W'. As usual take an exact tree
also on histories of probability zero.

Each normalised statistic x used in W has a residual version y
satisfying E[m y] ≤ n x. For rank we removed some winners. For
entropy the conditional answer is a function of G and history.
For a concave nonnegative function of each marginal, add back
the removed terms at their conditional probabilities, then use
Jensen on each label. Take all masses zero for an empty residual.
With g(x) = 3x − x²,

    n g(x) + (3−2x)(m y−n x) − m g(y)
        = (n−m)x² + m(y−x)² ≥ 0.

Thus E W' ≤ W − f, using the leading size term. The composed
always correct algorithm costs at least D = RW on average,
proving (1). Finite random trees suffice. One can also condition
on the coins of a terminating Las Vegas algorithm since the input
space is finite, discarding a common null set.

## Cheap rows at any chosen basis

Spend C expected comparisons to choose a basis B, either polarity
and a set of h₀ suspended outsiders. In the dual polarity reverse
the order too. Let g_d count members b of B with at most d cheaper
unsuspended exchange partners. There is no need to identify them.
For an absolute constant K,

    E g_d ≤ 36^d (35 E h₀ + 2(C + K(d+1)n)/R).               (2)

Run [nominations](../certificates/NOMINATION.md) for rounds 0 through d. In a
round with h suspended outsiders, nominate the cheapest available
member of each fundamental cocircuit, including the basis member
itself. Let w count distinct nominees. Suspend all nominated
outsiders for subsequent rounds. Round d has w_d ≥ g_d since
each of the counted rows now nominates itself. Choose a round
maximising w − 35h, doing nothing if the maximum is negative.
Write z for the nonnegative part of the maximum. Then

    g_d ≤ w_d ≤ 36^d (35h₀ + z),

since h grows by at most w and w ≤ 35h + z.

For the chosen round keep one row per distinct nominee and
provisionally contract the other basis members. The nominees
are the entire projected optimum with the suspended labels
absent. Each is outside its row's hyperplane, which contains
the contracted members and every available cheaper label.
Restoring suspended competitors cannot rescue any earlier
rejection. Thus the optimum on the core of w nominees and h
suspended labels is the full projected optimum and **all** its
winners are global winners. This is the
[restoration lemma](../../LinearMatroid/Nomination.lean).

In the reversed dual of this core, rank h, sample at rate 1/18.
Use the ceiling solver for the sample and [filter](../sampling/SAMPLE_CUT.md)
the entire dual core. Conditional on the input and core the expected
sample solve costs at most 9R(w+h)/18 and at most 18h labels survive
in expectation. Each rejection certifies an original working-polarity
winner. The nominal rounds and filtering together cost at most
K(d+1)n in expectation. On a skipped round use w=h=0 for this bill.
Subtract the sample cost in (1) to get

    R E[(w+h) − 18h − (w+h)/2] ≤ C + K(d+1)n.

The bracket is z/2. This proves (2), including the case where all
choices depend on earlier comparisons. No posterior independence
or lower bound on H(G) was needed.

## Uniformly over all candidate bases

Close the comparison transcript P transitively. For any basis B
retain an exchange b → x unless P certifies b cheaper than x.
Thus a known improving exchange is **retained**. At G the retained
edges are exactly the unverified exchanges. For a set Z of removed
vertices count the vertices outside Z of remaining induced degree
at most d. Let L_d(P,s) be the maximum count over **all** bases
and all |Z| ≤ s. Then

    E L_d(P,s) ≤ 2 · 36^d (35s + 2(C + K(d+1)n)/R).           (3)

Indeed find a maximising pair by free search. Orient so that
at least half the counted vertices are rows, suspend the removed
outsiders and use (2). Every cheaper unsuspended partner must
contribute to remaining degree. In particular on the hard
sequence, after any linear experiment and removal of any o(n)
vertices, only o(n) vertices in expectation can have bounded
degree, even under the best choice in hindsight. For s = 0 and
C = O(n), the same holds up to d = floor((log₃₆ R)/2).

This also implies a matching of linear size. Otherwise the
endpoints of a maximal matching could be removed, leaving only
isolates. More precisely at d = 0 the score argument can be
used with the actual cover size, without a deterministic cap:
choose a minimum cover of size s across all bases after P, orient
towards the larger uncovered side, and apply (2). This gives
n ≤ 71 E s + 4(C+Kn)/R.

## The hidden forest code gets cheaper

Take L = ⌈log₂ n⌉, cap L³ and the actual closing construction in
[DENSE_SEAL](../general/DENSE_SEAL.md). Fix d ≥ 2. The full price search
with O(d 2048^d n) comparisons certifies all crossings outside a
set of at most n/(8192 d 2048^d) vertices. Use the unsampled
trigger version of that search, namely [SEAL §3](../general/SEAL.md#3-prices-pay-only-for-crossing-edges)
with the full trigger mask, trigger ranks and parameter
⌈21 · 8192 d 2048^d⌉. At the actual basis every closed
vertex outside this set of internal degree less than d therefore
counts towards (3). Adding the exceptional set back, the expected
fraction of low-degree closed vertices is

    O((36/2048)^d / d + d (36·2048)^d / R).

The hidden blocks were defined before this experiment. Consequently
this is a property of their distribution even without running the
search. For d = max(2, floor(log_{36·2048}(R)/2)), the fraction
is O(1/d). The same bound holds at the root for either polarity.

For clarity the [dominating set code](../general/DENSE_SEAL.md#3-a-short-code-when-the-test-fails)
only needs a slight averaging change. If u closed vertices have
low degree, a public mask at density ln(d)/d has expected size
n ln(d)/d, at most u+n/d expected missed vertices, and at most
u+n/d expected sampled closed components. A public list of O(n²)
masks gives simultaneous constant-factor bounds for every hidden
graph, by the same union bound. Add a neighbour per missed vertex
and up to two connectors per sampled component, encoding these
O(u+n/d) extra vertices by a subset code. Name degrees on the
selected set, and order the trees with O(n/L²) bits. Given G the
decoded trees determine each winner's closing block, with one
terminal symbol. The subset entropy bound and Jensen now give
expected code length

    O(n log₂(2d)/d + n/L² + log n) = o(n)

when R diverges. Thus even an instance with strongly dependent
winner bits must have compressible closing assignments on this
record sequence. The [local price theorem](../rivals/LOCAL_DECISION_PRICE.md)
extends this to overlapping subproblems using their prediction
errors, without requiring those minors to be records themselves.
The proposals must be specified by the paid transcript. The path
bound controls a maximum of conditional means, not a sum over
depths. A short hidden description alone does not find the comparisons.

[DecisionPrice.lean](../../LinearMatroid/DecisionPrice.lean) verifies the
perspective inequality, price deduction, sample cancellation and
geometric amplification. The nomination core uses the existing
rank proof. The conditional record argument, minimax, expected
comparison costs and code analysis are written proofs.

[Keeping any subset of rows](../certificates/ROW_BLOCKS.md) gives a simultaneous component bound and lets us price just selected closing blocks.
