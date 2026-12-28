# Pay for rival discovery again on a smaller set of priorities

[Overlapping groups](../general/OVERLAP_SCOPES.md) allow a tester to return
several trees per draw and count each disagreement once.

[Sparse price chains](../general/SPARSE_SCOPES.md) supply the repeated-key
tester for fractional covers by bounded induced matching graphs.

[Choosing rivals after sampling](../trees/TREE_REPLAY.md) gives a constant
number of adaptive tester runs for certain random tree distributions.
The matching can change with the sample. The general case remains open.

[Sampling adaptive trees](../trees/ADAPTIVE_TREES.md) left a gap. Discovering
rivals can require linear work even for a very weak test. Paying that
cost on every independent draw could lose a factor of log of log-star.

Here is a different sufficient condition for linear comparisons.
It permits **fresh linear-cost discovery on ordinary inputs**, with no
cache and no common preliminary transcript. It needs a saving on inputs
where many labels have the same priority. In particular a tester using
geometrically shrinking comparison batches suffices.
Finding a universally effective tester remains open.

The idea is to use just one stage of compression. Pay for the resulting
approximate order by recursively optimising on **all the same elements**
with fewer distinct keys. Then repair on fewer elements, possibly using
all the original keys. Each kind of recursive call pays in a different
way. No repeated-key optimisation theorem is needed.

## A theorem about ordinary testers

A tester sees a strict order P by comparisons and returns a binary tree
on some of the V elements. It can use randomness. As in
[adaptive trees](../trees/ADAPTIVE_TREES.md), its score on a matching of
P-increasing pairs is the number it can [route simultaneously](../trees/TREE_SLOTS.md)
at width k, maximised in hindsight. Write G for greedy minimum basis.

Suppose on every matroid in question, including dual minors, the
following holds for some constants β > 0 and k ≥ 1.

* For every P,Q with |G(P) − G(Q)| > V/192, some matching J of
  reversals between them has expected score at least βV. J can
  depend on both orders and must be chosen before the tester coins.
  It may be the [exchange matching](../exchanges/EXCHANGE_PACKING.md).
* The tester runs in adaptive batches. In batch i it requests dᵢ
  comparisons, all determined before that batch. A batch may also
  request set extrema. For such a batch add to dᵢ the number of
  extrema requested and the size of the union of their sets.
  For some fixed 0 < p < 1 on each order,

      E Σᵢ dᵢ^p = O(V^p).

**Then exact optimisation takes expected O(V) comparisons on each
input.** Boundedly many batches of expected linear size suffice, as
do arbitrarily many with E dᵢ ≤ C V ρⁱ for fixed ρ < 1 by concavity.
For instance the independent hidden translations permit a single batch
of selector comparisons for their promised flips. This is an example
of the discovery cost condition, without a claim for all orders.

## The more general repeated-key theorem

Let m distinct keys govern V occurrences with public tie order inside
each key. Write x = V/m, L(x) = 512 + ln x, and fix 0 < δ ≤ 1. Allow
an arbitrary adaptive tester on these occurrences with

    expected comparison cost O(V / L(x)^(1+δ)),
    ln(2+k) = O(x / L(x)^δ).

Use the same score condition, now for the actual P and **any** strict Q
on occurrences. Q may separate copies. The tester may know the grouping
and only needs to work on P respecting it. Require this for all groupings
of all dual minors, with uniform constants. The exact expected bound is

    O(Φ(V,m)),        Φ(V,m) = V / L(V/m)^δ.

In particular the first theorem follows. Run its ordinary tester on the
tie-broken order. Simulating batch i costs O(m ln(1+dᵢ/m)) expected
comparisons. For dᵢ ≥ m use [set maxima](../../THEORY.md#verification-and-sampling),
selecting the correct tied occurrence structurally in each set.
For dᵢ < m use direct comparisons and set maxima on just the union
of the sets, costing O(dᵢ). Thus batches cost O(m^(1−p) dᵢ^p)
and sum in expectation to O(V/x^(1−p)). This fits the displayed
cost even for δ = 1.

## One compression pass

For now let ε > 0 be a small fixed constant. Choose an integer b ≥ 2
with 2b ≤ V. There is a preparation using

    O_ε(ln(2b)) independent runs of the tester,
    O_ε(m ln(2+xkb)) further expected comparisons.

It defines a proxy order Q on the V occurrences using at most V/b + 1
keys. For every fixed input,

    E_preparation max_J E_fresh score(T,P,J) ≤ εV,

where J ranges over all matchings reversed by Q. Only the proxy keys
and public ties are needed for the recursive call.

Here are explicit parameters. Assume 0 < ε < 1 and set

    α = ε/4,   q = ⌈128/ε⌉,   l = ⌈4b ln(128/ε)⌉,
    t = ⌈1024 k b l / ε⌉,   h = ⌈ln(256 l/(α ε))/α⌉.

Partition each tester tree into blocks smaller than 2t by at most V/t
cuts, chopping residual subtrees as they reach t. Use a fixed rule.
Start with both representatives of each occurrence equal to itself.

1. Draw h trees. Request all pairs within each block in each tree.
2. Retain ⌊V/(2b)⌋ uniformly sampled occurrences. Draw q more trees
   independently. For z take U(z) to be the least retained occurrence
   at least z in any of its sampled blocks, including z if retained.
   Missing means +∞. Repeat independently in reverse for D(z), using
   −∞ when missing. Request all internal block comparisons for these
   draws too.
3. Freeze the comparison transcript. Give z the key g(z) equal to the
   greatest D(v) over all known predecessors v of z including z.
   Break ties by a topological order of the frozen comparisons.
   Include the original public within-key inequalities when freezing.

Step 3 uses V set maxima on m original keys, with the correct public
tie representative for each set. It returns actual occurrence IDs or
bottom. Group identical results together. Distinct results can be
compared with at most one original comparison even when their original
keys coincide. All requests in steps 1 and 2 beyond running the testers
total O(Vt(h+2q)), so batching them on m keys gives the stated bound.
The proxy respects frozen comparisons, and U(z) < D(w) implies z
precedes w in Q by [propagation](../trees/ADAPTIVE_TREES.md#stop-without-sorting).

### Only close neighbours need to be sampled

Fix P. Weight each possible fresh tree by its probability. For analysis
choose arbitrary admissible scoring graphs on the trees. Charge an
occurrence in a tree at the weight of that tree. For the upper pass
charge as follows, and use the reversed rule for the lower pass.

* Charge if that tree offers a strictly better upper representative
  than U(z). Expected total ≤ V/(q+1) by exchangeability conditional
  on retention.
* Charge if the l consecutive block positions starting at z exist
  and none is retained. Expected total ≤ V exp(−l/(4b)), since at
  least a 1/(4b) fraction is sampled.
* For an external arc z → w with U(z) ≥ w charge its source if still
  live. For the lower pass test D(w) ≤ U(z) on the surviving arcs.
  As in [shared representatives](../trees/SHARED_REPS.md#why-the-shared-maps-work),
  at most kl sources per directed cut need this last charge. Indeed
  choose one violation per source and group by first cut leaving
  its block. Fewer than l positions from its old key up to the target
  bound are in the block, by the first two charges. Every l-th source
  in increasing order therefore forms a triangular list, using the
  previous strict invariant on cross arcs. Each old key here is an
  individual occurrence. The total per pass is at most 2Vkl/t.

For the last bullet do both graph-independent charges first in each
pass. All live external arcs now have U(z) < D(w). The same holds
for a live **internal** arc whose closed interval in the block has
at least 2l positions. Its first and last l positions are disjoint.
The upper representative comes no later than the end of the first
window and the lower no earlier than the start of the last. This
works even if both came from other trees.

The first two actual charges and the third numerical bound over both
passes total W with E W ≤ εV/4, uniformly over graphs. Thus a reversed
pair can survive only as a close internal pair. At most 2Vl pairs per
tree are close, irrespective of k and t. At most 2Vl/α pairs have
close probability at least α. In expectation at most εV/128 of those
escape the h draws, by multiplying by exp(−αh). Call their number M.
Closeness need never be inspected by the learner.

For any reversal matching choose the best graph on each tree. Outside
the M exceptions the mass scoring a reversed pair is at most α plus
its endpoint charges. Indeed a high-probability close pair seen even
once internally was compared. Sum over disjoint pairs to get at most
αV/2 + W + M, proving the compression guarantee. Using all internal
pairs in the probability bound instead would cost additional tester
runs depending on k.

## Close the recursion

Choose a fixed integer A with (1+A)^δ ≥ 128. Use
b = ⌈2 exp(A L(x))⌉. If 2b > V sort the m keys directly, since
ln(2+m) = O_δ(L(x)). Otherwise use the pass above with
ε = min(β/192,1/2). The tester runs cost O(Φ) in total, since
ln(2b) = O_δ(L(x)). The remaining O(m(L(x)+ln(2+k))) comparisons
also fit O(Φ), using boundedness of L(x)^(1+δ)/x for x ≥ 1.

Recursively solve the proxy, obtaining B = G(Q). The probability
of more than V/192 misses is at most ε/β by the score condition,
so expected misses are at most V/96. Now use [fresh repair](../repair/PREDICT.md)
on occurrences with the original keys. Dualise before prediction
if necessary, reversing keys and ties. Each filter costs
O(m ln(2+x)) by batching all circuit maxima and the subsequent
tests on the m keys. Sampling is still by occurrence. The three
repair calls have expected total volume at most 31V/32, each
inheriting at most m keys.

The proxy has m′ ≤ V/b + 1 ≤ 2V/b keys. Thus L(V/m′) ≥ (1+A)L(x)
and the proxy costs at most Φ/128 in potential. For each nonempty
repair child with v occurrences and u keys let y = v/u. Then

    (L(x)/L(y))^δ ≤ 1 + x/(512y).

This is immediate for x ≤ y. Otherwise drop the exponent and use
ln(x/y) ≤ x/y. Hence the child's potential in units of 1/L(x)^δ is
at most v + xu/512 ≤ v + V/512. The expected total potential ratio is

    ≤ 1/128 + 31/32 + 3/512 ≤ 63/64.

Empty calls cost zero. Define the analysis tree using the mathematical
answers to all recursive calls, including the proxy. Conditional on
each input use fresh coins. The expected sum of potentials is at
most 64 times the initial potential. Nonempty nodes have potential
bounded away from zero, so the tree is finite almost surely. Induction
on that tree gives exactness and the expected comparison bound.

## What this leaves open

The result handles an adaptive tester with many rounds, even if its
reported tree varies on every run. It gives no unrestricted way to
speed up an arbitrary serial comparison algorithm on repeated keys.
A linear chain of single comparisons can violate the batch condition.
The test also needs to detect large disagreements on every required
input. The prior-specific hidden translations alone do not do this.

[Lean](../../LinearMatroid/RivalRecursion.lean) checks disjoint windows,
the local reversal charge and the potential arithmetic, extending
[the proxy lemmas](../../LinearMatroid/AdaptiveTrees.lean) and
[repair arithmetic](../../LinearMatroid/Repair.lean). The analytic estimates,
probability bounds and recursive composition are written proofs.

[The one-pass stress test](../../scripts/check_rival_recursion.py) checks the
internal window and reversal inequalities with public ties, absent
labels and tiny samples. It charges external failures directly.
It does not test the width estimate or implement recursive optimisation.
