# Hidden uniform blocks of unbounded size via two sampling rates

[Unequal reservations](WEIGHTED_GAP.md) allow heterogeneous forecasts and a mixture of uniform and nonuniform blocks.

[Separate denominators](QUOTA_GRID.md) remove the fixed-grid restriction with a larger power of F.

Consider any n-label matroid with a hidden strict cheap-first order.
Fix an integer q ≥ 2. An ordered partition into blocks X may have
**arbitrary sizes** g. Give each a proposed quota a with integer
p = qa/g. Require the fractions a/g to be nondecreasing. Denote by
r_X the rank on X after contracting previous blocks. Charge

    e_X = r_X(X) + a − 2 min_{S ⊆ X, |S|=a} r_X(S).

This is the maximum Hamming distance on X between greedy and selecting
the cheapest a, over all internal orders. Charge one more per deletion
required to make the input visit the blocks in order. The deleted
labels remain in the rank tests. Let h be the minimum total charge.

**Theorem (written proof).** Put H = 1 + log* n and
F = H ⌈log₂(2H)⌉². Exact Las Vegas optimisation takes expected O_q(n)
weight comparisons if h ≤ n/F²⁰⁰. Only M and q are supplied. The
algorithm is always exact. Unweighted searches may be exponential.

The exponent is deliberately loose. The point is to replace the
logarithms of n in the [sorted sample](../prediction/FLAG_SAMPLE.md)
by powers of F while dropping the size restriction of the
[bounded-block algorithm](BLOCK_ATOMS.md). For q = 2 the blocks
can include any mixture of even-size half selections, all winners
and all losers in the specified order. The theorem does not allow
arbitrary quota denominators with a uniform constant.

We use a sparse sample to leave small blocks intact and reduce large
blocks to short fragments. A denser sample predicts membership in
large blocks. Neither sample is sorted. A separate decoder figures
out where to trust each prediction.

## 1. A release shadows uniform selection

Fix a witnessing description. Write pᵢ = p on X. Group the true order
stably by the blocks. For any S define z(S) by freezing every label
outside S at pᵢ. In each block put p |S ∩ X| units on the cheapest
released labels, filling up to q per label in actual internal order.
Summing over X gives q Σ a units. This is a hypothetical computation.

There is a public **feasible** vector f, the sum of q basis masks,
with ‖f−p‖₁ = O_q(h). First choose a description minimising total
local defects while ignoring order deletions. Its forecasts differ
from p by at most 6qh by the [level merge](../prediction/FLAG_SAMPLE.md#1-two-estimates-from-interleaving-the-descriptions).
In each chosen block its forecast is a sum of q size-a sets, by
cyclically distributing the units among q colours. Turn each such
set into a local basis by retaining a maximal independent subset and
extending. This costs at most e_X bits per set. Concatenate to get f.

Run the [q-copy release](BLOCK_ATOMS.md#a-release-on-q-copies) with f.
That is, take the union of q copies of the parallel extension with q
clones per label, contract the first fᵢ clones and delete the rest
outside S, and greedily solve on S. Add back the reservations.
Write c(S) for the resulting counts. For **every** S,

    ‖c(S) − z(S)‖₁ = O_q(h).                                      (1)

To prove this, in each true block first decompose z into q size-a
sets and repair to local bases as above. Fix these repaired frozen
counts. Within that block, optimise the remaining released labels.
The uniform target on released clones was an initial segment of
the clone order. The repaired witness may use any clones of a label,
so take initial copies. Greedy has the same total released count
and wins at least as many clones in this initial segment. Thus its
distance to the target there is no larger than the witness distance.
Together the local optima give a vector w with ‖w−z‖₁ ≤ q Σ e_X.

These local optima are exactly the global release at the repaired
reservations in grouped order. Indeed every local released prefix is
the released trace of a local w-tight set, where tight means equality
to q times rank. Otherwise some earlier released label could receive
one unit from a later one, by the tight-set intersection and union
argument in [block atoms](BLOCK_ATOMS.md). Add all preceding blocks
to obtain a globally tight witness. This bounds every released prefix
by the count attained in w. Changing the reservations to f and
restoring the real order moves O_q(h) clones. A single move replaces
at most one greedy winner, proving (1). The argument holds for every
permutation within each grouped block, with the order deletion charge
omitted if used in grouped order itself.

Two other consequences will be useful for arbitrary S.

* The c-atoms, defined by identical membership in all c-tight sets,
  contain at most one released label each. There is a tight-prefix
  atom order respecting released order, by the same tight trace argument.
* Among interior blocks (0 < p < q) with exactly one released label
  which is not an order deletion, at most O_q(h) fail to lie in that
  label's atom. Run the two [synchronised sweeps](COLOUR_PAIRS.md#an-atom-locates-the-unseen-endpoint)
  on the true block list and atom list, immediately before and after
  the released label's atom. The selected synchronisations preserve
  order because their labels survive the deletions. Charge fresh labels
  z on block steps and c on atom steps. On a block step with s labels
  already seen, the increment in q times rank is at most
  q max(0,a−s) + q e_X by extending or trimming to size a. The fresh
  z mass is at least q max(0,a−s). For singly hit interior blocks
  it is p(g−s), saving at least one unit at any proper nonempty split.
  Atom steps cost at most fresh c mass. The total available savings
  are O_q(h) by (1), the defect sum and |Σ a − r(E)| ≤ Σ e_X.

## 2. Predict the effect of releasing each label alone

Sample S independently at rate δ. For each i obtain the sign of

    c(S ∪ {i})ᵢ − fᵢ.

For i in S read it directly. Otherwise use the [half-vote rule](HALF_VOTES.md#algorithm)
with q copies. Test whether one unit can move at c from a dearer
sampled label to i or from i to a cheaper sampled label. The two
directions cannot coexist, as composing those tight-set implications
would give an improving transfer within S. If neither exists c is
optimal in the enlarged problem by the basis exchange test on clones.
If one exists the count must change, since keeping it fixed leaves
the old solution optimal. For example if only an increase is possible,
restrict the enlarged problem by forbidding increases. It then has no
improving exchange and c is optimal there. This proves the sign rule.
Shared set extrema over S and one comparison per nonempty query
cost expected O(n) comparisons. The sample solve costs expected
O(n + F δ n) by [sparse count repair](../repair/PRICE_ROUNDS.md)
with zero forecasts and rank at most q|S| on the released copies.

Compared with the analogous ideal signs using z and p, only O_q(h/δ)
signs are wrong in expectation. Indeed whether the two signs for i
disagree when i is included is independent of i's own coin. On S
the number of disagreements is O_q(h) by (1) and integrality.

For an interior block and label with m other sampled labels there,
j of them cheaper, the ideal count is

    min(q, max(0,p(m+1)−qj)).

Its sign relative to p is the sign of pm−qj. For a fixed sample
of size l inside the block, unsampled zero signs therefore occupy
at most one gap after exactly pl/q sampled labels, and at most
one sampled label has zero sign.

## 3. Two pilots

Use independent samples at rates F⁻¹ (dense) and F⁻⁵ (sparse).
For fᵢ = 0 or q always predict the corresponding bit and exclude
that label from further work. Discrepancies with p affect O_q(h)
labels. On other labels take the positive dense sign as a prediction
of membership, the other signs as nonmembership. Let R contain just
the interior-forecast labels with sparse sign zero.

**Dense predictions.** On blocks of size g ≥ F³ the total expected
error relative to uniform selection is O_q(n/F + Fh). On an interior
block the ideal positive signs on S give a prefix of the sampled
labels of length differing from l a/g by at most two, using the
formula above with m = l−1. The number of samples among the true
first a has conditional mean l a/g and variance at most l under
uniform sampling given l. Thus expected errors on sampled labels
are O(1+√(g/F)). Divide by the inclusion probability as in Section 2.
This gives O(F+√(Fg)) = O(g/F) per such block. Add the sign errors.
Pure blocks agree except at forecast mismatches.

**Small blocks.** For g ≤ F⁴ the chance of a sparse hit is at most
1/F. For an unhit interior block all ideal sparse signs are zero.
Thus up to expected O_q(n/F + F⁹h) labels, blocks of size at most
F⁴ are either pure or wholly in R. Here we charge the whole small
block for even one sign error or forecast mismatch.

**Fragment size.** Put b = F⁷. The expected number of labels in
fragments X ∩ R of size greater than b is

    O_q(F⁵h + n exp(−Ω(F²))).                                    (3)

Indeed for a block with g > b the sparse sample size l is below
g/(2F⁵) with probability exp(−Ω(g/F⁵)). Otherwise, conditional on
l, the l+1 unsampled gaps form a uniform weak composition of g−l.
The particular gap specified by l has probability at most
(1−l/g)^u of length at least u, by the ratio of binomial coefficients.
There is no union over all gaps. Thus the ideal zero set has size
more than b/2 with probability exp(−Ω(F²)). Pure blocks have no
ideal interior labels. If the actual fragment exceeds b while the
ideal one has size at most b/2, charge its size to twice the number
of sign errors and forecast mismatches there. This proves (3).

## 4. Recover the fragments by releases confined to R

The following details track the dependence on b which was suppressed
in [block atoms](BLOCK_ATOMS.md). Write O throughout with constants
depending only on q. Assume h ≤ n/F²⁰⁰. The useful fragments are
nonempty X ∩ R of size at most b in interior blocks, containing
no forecast mismatch or order deletion. Call the remaining R labels
bad, with count u. By (3) and charging b per mismatch or deletion,

    E u = O(n/F¹⁹⁰).

All further samples use fresh coins conditional on R. For S ⊆ R
let t count released pairs inside useful fragments. The absolute
distance of c from f is O(h+u+t) by (1). Indeed for a singly released
block z is p, and l ≥ 2 releases affect at most l ≤ 2 binom(l,2)
entries. Thus each such release costs expected O(n + F(h+u+t))
or O(|S| + F(h+u+t)) if charging only the released solve with
forecast f. No other weight comparisons are required for the atoms.

Set k = F¹⁰. Here are the parameters for the two-release construction.

1. Use 100 independent uniform k-colourings of R. Release each class,
   taking mutual nominations among R labels sharing the nominator's
   atom. Keep the union G, of degree less than d = 100k. Per colouring
   expected total t is at most nb/k, and total released size is at
   most n. Thus all colour solves together cost expected O(n).
   For an edge inside a useful fragment, both endpoints are unique
   in their own colours within that fragment except with probability
   ≤ 2b/k. If unique they nominate each other except for failures
   of the two-sweep guarantee of Section 1. Charge at most b² missing
   edges per failure. The expected number of missing within-fragment
   edges is O(k b² h + nb(2b/k)¹⁰⁰) = O(n/F¹⁷⁰).
2. Mark R at rate 1/(4d) and release marks with no marked neighbour.
   A within-fragment collision requires a missing edge. Thus E t is
   O(n/F¹⁷⁰). Use a product code on all counts centred at f with
   deviation probability F⁻²⁰⁰ per label, uniform on alternatives.
   Its expected negative log mass is O(n/F¹⁶⁹) by the distance bound.
   The [two tests for a fixed vector](PAIR_ATOMS.md#2-a-sparse-graph-and-the-first-release)
   apply to atoms restricted to R. For completeness, if an event
   c = v has probability at most exp(A − D(v)/B) for every v, then
   E D(c) ≤ B(A + entropy of c) by averaging the log inequality.
   Entropy is bounded by expected negative log code mass. Work
   conditionally on the history before the release and then average.
   Atoms of size > 2d contain a matching of nonedges of size at least
   a quarter of their total volume. Thin by O(d²) for disjoint closed
   neighbourhoods, then each such edge has probability Ω(1/d²) of
   both ends released, which is forbidden. Hence expected large-atom
   volume is O(d⁴ n/F¹⁶⁹) = O(n/F¹²⁹).
   For each split useful fragment choose a label outside some other
   member's atom. Require its mark and no other mark among its mates
   or neighbours. This costs probability Ω(1/d) since b ≤ d. Each
   event reads O(d) coins and each coin belongs to O(d) events,
   so thin by O(d²) for independence. At most O(h) successes are
   possible by Section 1. Applying Markov to the exponential of minus
   the success count as in the linked proof gives expected split
   count O(d³(h+n/F¹⁶⁹)) = O(n/F¹³⁹).
3. Use atoms restricted to R of size ≤ K = 2d as groups. Set other
   R labels aside as singleton groups. In each small group release
   one uniform label with probability group size divided by K, and
   none otherwise, independently. Use no set-aside labels. Then
   E t ≤ b² times expected split count, hence O(n/F¹²⁵). The same
   code has expected negative log mass O(n/F¹²⁴). Both post-colouring
   solves cost expected O(n).

## 5. The local rank oracle must include reservations

Use the matroid D on q clones per label in R obtained by freezing
f outside R in the union. Specifically contract the reserved clones
and delete the remaining outside copies. The last release gives a
basis B of D by taking the computed counts on R and first clones
at each label. Indeed f is feasible and all exterior reservations
are respected. No improving exchange at B can join two released
labels, since it would also improve the last release with the other
counts fixed.

By the [matching test](PAIR_ATOMS.md#3-a-second-release-controls-cross-group-exchanges),
the expected maximum matching size of improving exchanges between
distinct small groups is O(q K³ n/F¹²⁴) = O(n/F⁹⁴). In detail a
matching on clones retains at least a 1/(2qK) fraction disjoint
even in groups. Each remaining exchange would be exposed with
probability 1/K² independently. Use the log inequality on the last
counts, which determine B. Thus cross-group improving exchanges
are covered by Z of expected size O(n/F⁹⁴), including all set-aside
clones. This cover is for analysis only.

Form N by freezing B outside each group in D and summing the resulting
local minors. By [localisation](PAIR_ATOMS.md#4-what-the-reference-basis-lets-us-compute)
its greedy answer differs from D by at most 4|Z| bits. This remains
true when permuting labels inside any useful fragments wholly within
their groups, in grouped order after adding the q copies of the order
deletions to Z. In fact every changed cross comparison must touch
a deletion. The greedy counts of D in this order differ in total by
O(h) from z(R) for the permuted order by (1), now applied to grouped
order without deletions. No comparison transcript is assumed to
remain valid under these permutations.

Exclude small groups containing bad labels or pieces of split fragments.
Their expected number is at most E u plus b times expected split count.
In every other small group demand agreement of N's counts with the
ideal for **all** internal permutations of its fragments, visiting
fragments in their hidden order. Choose a damaging permutation in
each failing group simultaneously, as in [block atoms](BLOCK_ATOMS.md#recover-hidden-local-rank-functions).
Only O(h+|Z|) additional groups can fail.

On a surviving group use local rank on whole bundles of clones.
The rank increment on any subset of s labels of a fragment Y after
earlier fragments equals

    min(qs, p |Y|).

Indeed put that subset first and use the agreement of greedy counts.
The forecast f on these bundles is feasible by diminishing returns
over the successive fragments, with every whole-fragment prefix tight.
A proper nonempty subset of Y has strict slack since 0 < p < q.
Consequently the inseparability classes for tight sets of bundles
are exactly the fragments, by union and intersection with prefixes.

Enumerate those tight sets on each small group, skipping malformed
groups, with arbitrary guesses on failures. The expected number of
labels not in correctly recovered fragments is at most the expected
set-aside volume plus K times the expected number of excluded or
failing groups, hence O(n/F). There is no charge for *all* labels
of an original block when one fragment is damaged.

## 6. Use the estimates in their respective size ranges

Default to the dense prediction outside R and on recovered fragments
larger than F³. On recovered fragments of size at most F³ with
constant interior f, select the cheapest floor(fᵢ |Y|/q) labels
in linear comparisons. This costs O(n) in total.

* For g ≤ F⁴, up to the small-block exceptions of Section 3 and
  fragment recovery errors, each interior block survives intact.
  Selection is exact for g ≤ F³. Above that threshold the dense
  prediction is accurate in aggregate.
* For g > F⁴ the dense predictor is already accurate. Overriding
  it on a correctly recovered short fragment changes at most F³
  labels per such block, hence at most n/F in total.

This gives O(n/F) expected errors against the ideal uniform answers.
They differ from the actual answer by at most Σ e_X plus twice the
number of order deletions by [inversion matching](../exchanges/INVERSION_MATCH.md).
Final sparse repair proves the result.

[Lean](../../LinearMatroid/UniformRelease.lean) checks the residue,
single-label sign, unique gap, strict fragment inequality and prefix
error arithmetic. The sampling, reconstruction and comparison bound
are written proofs. The power 200 is a convenience for separating the
estimates and is not optimised.
