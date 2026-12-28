# Local price searches on overlapping sets

[Sparse chains](SPARSE_SCOPES.md) remove the trace condition from
the linear bound below. The simpler direct proof still works with it.

A single [price chain](../prices/PRICE_CHAIN.md) can be expensive
on independent pairs. Each pair might want a different gap, in
arbitrary order. Give different groups of labels their own chains.
Which groups should we use if a label belongs to many of them?

Here is a fractional covering criterion. The groups are public.
Each group can help with different exchanges depending on the
**entire** unknown basis. We never pay to describe that basis
separately for every group.

## Two bounds

Work with a strict cheap-first order, public tie breaks and free
unweighted computation. Fix constants K,t ≥ 1. Give subsets S of
the ground set nonnegative rational weights w(S), allowing tagged
duplicates. Call these subsets scopes. Each label belongs to scopes
of total weight at most K.

For each basis G choose one bipartite graph per scope on its labels.
Its edges must be fundamental exchanges at G, from members to
nonmembers. The choices must satisfy the following requirements.

* In each graph the largest induced matching has size at most t.
  Count chords in **that graph**. It is fine to include extra
  exchanges to make this work.
* Every exchange e at G belongs to graphs of total weight at least
  one. Denote this set of scopes by R(e).

Fix these choices before seeing any sampling coins. They can be
computed for each hypothetical G by free search. For a winner x,
look at the ranges R(x,y) over its exchangeable outsiders y.
On any list of l scopes through x, a range marks a subset of the
l positions. Let g(l) bound the number of distinct subsets, uniformly
in x and G. This is a **local** bound. Different winners need not
have the same ranges. For instance intervals in some ordering of
the scopes through x give g(l) ≤ (l+1)², even if that ordering
depends on G.

**Theorem (written proof).** Put H = 1 + log* n. There is an exact
Las Vegas algorithm with the following expected weight comparison
bounds on each input.

1. O(n) if g(l) is polynomial in l with uniform constants.
   More precisely only one finite scale in the sampling test below
   matters. The condition is needed only on the winner side.
2. O(n log₂(2+H)) with **no** restriction on the local ranges.

For comparison, [fractional tree covers](../trees/SHARED_REPS.md)
give linear comparisons for bounded triangular length across cuts
of public trees. Here an entire scope can be a long staircase,
with arbitrarily long triangular lists in its chosen graph. Its
internal ordering is hidden. The second bound incurs the cost of
learning layouts afresh.

Both promises pass to minors. Lift each minor basis to a fixed
parent basis, as in [hidden cuts](HIDDEN_CUTS.md), and restrict all
graphs and scopes to surviving labels. Keep the tags. Graphs
restrict by induced subgraphs and range lists can only lose
columns or rows. For a reversed dual call, predict in the primal
minor and complement. It therefore suffices to predict with n/96
expected misses and apply [fresh repair](../repair/PREDICT.md).

A simple example uses a direct sum of staircases, one scope per
summand. It also permits arbitrary overlap by taking the unions
of pairs of summands at weight 1/(s−1) for s ≥ 2 summands. Each
exchange graph in a summand is a chain graph. Indeed at a nested
quota basis an outsider can replace any winner in the smallest
tight prefix containing that outsider, and only those winners.
Thus t = 2 suffices, with all ranges at a winner identical. The
global induced matching number can grow like s. The example also
has simpler solvers.

## Shared mask, separate chains

Take any public list of selected scopes, possibly repeated and
possibly shrunk to subsets. Write V for their total cardinality.
In O((n+V) log₂(2t)/δ) comparisons, for fixed 0 < δ ≤ 1, obtain
a sorted chain in each scope. Except for at most δ(n+V)
**occurrences** in total, all the true selected edges x → y have
certified witnesses on the chain of their scope,

    x ≤ u(x) < l(y) ≤ y.

Here u is the first chain member certified weakly above x, and l
the last certified weakly below y. Missing witnesses are allowed
only where the guarantee makes no demand. Comparisons and positions
are local. There is no merge of the chains.

To see this, send one n-bit basis mask for the entire list.
It determines every graph. For each restricted graph on v labels
use the [induced matching code](../prices/PRICE_CHAIN.md#4-counting-prices-via-a-forbidden-minor)
in its local order. The latest neighbour counts, order of selected
neighbours and rank mask cost O(v log₂(2t)) bits. Any antichain
of selected neighbours induces a matching in the specified graph.
The resulting local gap prices satisfy the required inequalities.

Run both stages of the price algorithm with one population over
the **joint** menu. In the insertion stage give each nonempty
scope its own tree shape. All shapes together cost at most 3V
bits. There are V arrivals and each boosts total mass by at most
a factor two. In the second stage rebuild with one rank mask per
chain, at most V bits in total, and at most 2V probe rows.
Consequently with b probes up to constant factors the sum of the
two exception counts is O((n+V) log₂(2t)/b). The chain witnesses
follow from the separator argument there. Choosing b accordingly
proves the claim. Even if V is tiny we budget the n-bit mask once.

## A shared random sample for all winners

Write W for total scope weight. Ignore empty scopes. With no
exchanges return the unique basis directly. Otherwise W ≥ 1.
Choose a constant integer m ≥ 8K so large that

    1/m + 2 g(2m) 2^(−floor(m/(2K))) ≤ 1/512.

Draw ceil(4mW) independent scopes with probabilities w(S)/W.
The expected total size is at most (4m+1)Kn. Run the joint search
on this list with δ = 1/(512(1+(4m+1)K)). Return greedy in any
linear extension of all comparisons.

Fix a winner x with a neighbour. Its incident weight a lies in
[1,K]. The number of incident draws has mean μ ≥ 4m and variance
at most μ. The probability of fewer than m is at most 1/m by
Chebyshev. In an infinite continuation the first m incident scopes
are independent draws from the normalised local distribution.
Every required range has probability at least 1/K there.

Here is the finite sampling argument. If the first m local draws
miss any range, fix one missed range by a public rule. In a second
independent list of m draws it has mean count at least m/K and
variance at most the mean. Thus with probability at least 1/2 it
appears at least k = floor(m/(2K)) times. Pair corresponding draws
and independently swap or keep each pair. The joint law is
unchanged. Given the two lists, each trace on their 2m positions
has probability at most 2^(−k) of missing the front and hitting
the back at least k times. A double hit in a pair makes this
impossible, otherwise at least k swaps are prescribed. Union over
traces and multiply by two. This gives the second term above.

Thus at most n/512 winners in expectation miss even one required
range. For all other winners every edge appears somewhere, with
**both endpoints** in that sampled scope. A reversed exchange
must meet a failed winner or an exceptional occurrence's label.
By the [inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
expected misses are at most n/256. No matching was fixed before
the sample. This is why a bound on the probability of missing
each individual edge would have been insufficient.

## Without a bound on the traces

Use [adaptive tree discovery](../trees/ADAPTIVE_TREES.md#what-a-test-gets-to-do).
We construct its tester. In an independent common stream as above,
assign each label to its **first** incident scope. Labels of zero
load can be left aside. For a finite implementation randomly
permute equal-weight tickets after clearing denominators. The first
ticket among any union of incident families is uniform there.

For a fixed exchange x → y, the probability that both are assigned
to the same scope carrying this edge is at least 1/(2K). Indeed
their union of incident families weighs at most 2K and the first
ticket in it need only belong to R(x,y). Restrict each scope to
its assigned labels. The joint pass now has V ≤ n. Independently
give each label one fair role, source or target. The correct roles
for a given edge occur with probability 1/4.

In each scope order the sources by u and the targets by l in
one common list of chain positions, omitting missing witnesses.
Put targets before sources at equal positions. Use a binary comb
in this order. Any earlier source and later target give a true
inequality, by their chain witnesses. Include **all** these arcs
for scoring. Across each prefix cut they form a rectangle in
the forward direction and there are no reverse arcs. Singleton
cuts also have triangular length at most one. Join the combs by
any binary tree, adding omitted labels separately, with no scoring
arcs between combs. The tester sees the witnesses and roles and
can output this tree without G.

For any fixed matching J of exchanges reversed in another order,
the expected score is at least

    |J|/(8K) − 2δn.

Indeed count correct assignments and roles before removing the
exceptional occurrences. Each exception costs at most one pair.
With δ = 1/(8192K) this is at least
(|J|−n/512)/(8K). Use a feasible inversion matching for each
alternative order. The tester costs O(n) comparisons and meets
the adaptive tree theorem at width one, giving the second bound.
Here the matching must be fixed before each **fresh** test. The
adaptive tree theorem handles the learner's dependence on earlier
tests.

## Limits

Fixed scopes with bounded load and width cannot cover every
matroid. In the [hidden shifts](../rivals/RIVAL_SHIFTS.md) there
are r shifts, each demanding r edges on the same 2r targets.
Each shift induces exactly a matching on the targets. A scope
with v targets can supply at most t edges per shift and at most
v² distinct edges overall since the shifts are edge-disjoint.
Thus it supplies at most min(rt,v²) ≤ v√(rt) requests. Summing
with weights gives r² ≤ 2rK√(rt), or K ≥ √(r/t)/2.

Both algorithms allow a **common preliminary transcript** at
linear cost on each required input, followed by freely computable
weights and graph rules. Only the actual optimum must meet the
promise after that transcript, with a public graph rule for each
hypothetical basis. The shift lower bound concerns fixed scopes.
The open question is how to construct such a preparation on
arbitrary matroids.

[ScopePrices.lean](../../LinearMatroid/ScopePrices.lean) checks the
paired-swap counting bound, the sum over traces, inclusion for
first incident entries and the chain inequality for a rectangle.
The sampling laws, joint price algorithm and reduction to the
adaptive tree theorem remain written arguments.
