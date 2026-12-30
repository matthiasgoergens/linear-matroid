# Linear comparisons with bounded hidden blocks of arbitrary local type

[Uniform fragments](UNBOUNDED_UNIFORM.md) remove the size bound for hidden uniform blocks on a fixed quota grid.

The [two releases for pivotal pairs](PAIR_ATOMS.md) do not require
pairs or uniform matroids. They can also tolerate labels moved across
the entire input. The trick is to test **all permutations inside each
hidden block** in the analysis. The algorithm never queries them.

## Theorem

Fix positive integers b,q. Give each label i a public integer offset
wᵢ in [0,q], for example zero. A description of the strict cheap-first
input consists of an ordered partition into blocks X of size at most b
and nondecreasing integer levels λ_X in [−q,q]. Write pᵢ = wᵢ + λ_X,
required to be in [0,q]. Contract earlier blocks and restrict to X
to obtain the hidden local rank r_X. A regular block must satisfy

    p(X) = q r_X(X),     p(S) < q r_X(S) for ∅ ⊊ S ⊊ X.             (1)

Here p(S) denotes a sum. Other blocks are exceptional. Charge one per
label in exceptional blocks and one per deletion needed to leave the
actual order visiting the blocks in sequence. Deletions do not remove
labels from the rank calculations. Let h be the minimum total charge.
All singletons at level zero are always allowed at cost at most n.

With H = 1 + log* n, F = H ⌈log₂(2H)⌉², for any integer k ≥ 2 and
L = log₂(2k), exact optimisation costs expected

    O_{b,q}(n + F(n/k + h k⁵ L²))                                 (2)

weight comparisons on every input. Thus at k = F it is linear when
h ≤ n/(F⁶ log₂²(2F)). No description or error bound is supplied.
Unweighted work is free. The algorithm is Las Vegas.

For zero offsets one can take q = b! and use the local rank fractions
in nondecreasing order. Condition (1) asks that every proper nonempty
subset have strictly greater rank per label than the full block.
For example truncating the direct sum of four parallel pairs to
rank two gives a valid eight-label block. Greedy must avoid choosing
two members of the same pair. With offsets, even the forecasts inside
one block may differ. Compare the [sorted sample](../prediction/FLAG_TRANSFER.md),
which allows unbounded sizes with a different error budget.

## Find a forecast before seeing the weights

Fix a true witness P. Choose a description Q minimising the exceptional
label count alone, ignoring the input order. This uses no comparisons.
Write f for its vector. Then

    Σ |fᵢ − pᵢ| ≤ 6qh.

Indeed interleave the lists by level, keeping each list in order.
When a regular block appears, the increment in q times rank of
the union so far costs at most the forecast of its fresh labels,
by diminishing returns and (1) on the part already seen. Exceptional
blocks add at most q per label above that bill. The first occurrence
of a label has the smaller forecast by the common offset. Thus
Σ min(fᵢ,pᵢ) ≥ q r(E) − 2qh while each total is ≤ q r(E) + qh.

For analysis declare entire blocks bad if exceptional, touched by
an order deletion or containing a forecast mismatch. Their total
size is O_{b,q}(h) by integrality. Stable grouping in P order preserves
the subsequence left after the order deletions. In this grouped order all blocks are consecutive.
The nonbad labels have the same relative order in both lists.

## A release on q copies

Reserve fᵢ of q copies at each frozen label outside a release S.
Use the union of q copies of the parallel extension as in
[half elimination](HALF_ELIMINATION.md#one-solve-on-the-exterior).
Scan reserved copies first, released labels in true order with all
q copies together next, then the other copies in public order.
Write c for the counts and t for the number of unordered label pairs
in the same nonbad block with both ends released.

The following statements have constants depending only on b,q.

1. The number of coordinates differing from f and the total absolute
   forecast error are O(h+t). The solve costs expected O(n+F(h+t))
   by [sparse count repair](../repair/PRICE_ROUNDS.md).
2. For tight sets c(U) = q r(U), the atoms have at most one released
   label each. For any fixed basis in a decomposition of c into q
   bases there is no improving exchange between two released labels.
3. Among nonbad blocks with exactly one released label, only O(h)
   fail to lie entirely inside the atom of that label.

To prove these statements first work in grouped order. On every
nonbad block the local forecast decomposes into q local bases by
the matroid union inequalities (1). Fix its frozen entries and
maximise the released counts lexicographically within the local
matroid in grouped order. This simultaneously maximises every
released prefix by the union scan with those feasible reservations.
On bad blocks prescribe, for example, counts of q copies of one
local basis on the frozen labels and do the same local maximisation.
Concatenate the local solutions to get a feasible vector z.
Whole block prefixes are tight. On nonbad blocks with zero or one
release z equals f since the total is fixed.

Here is why the global scan with these ideal frozen reservations
also returns z. For a local released prefix J there is a local
z-tight set whose released trace is J. Otherwise some earlier i in
J could receive a unit from a later j outside J. Indeed intersect
tight witnesses containing i and excluding j over j, then union over
i. A missing witness means the transfer obeys all rank inequalities
by integral slack, hence is feasible by matroid union. This would
contradict local optimality. Adjoin the preceding whole blocks to the
local set. The result is globally z-tight and its released trace
is the desired global prefix. No completion keeping the reservations
can do better there. This proves equality on every released prefix.

Change the bad frozen reservations to f and move the deleted labels
back to their actual positions in the released order. This moves O(h)
copies. Each single move changes at most one winner to another, by
diminishing returns. Consequently ‖c−z‖₁ = O(h), proving statement 1.
The same tight trace argument on the actual scan gives statement 2
even for infeasible reservations. A transfer keeping frozen counts
can preserve the exact winning exterior copies by relabelling
parallel clones. The exchange assertion follows by changing just
one constituent basis.

For statement 3 use the two synchronised sweeps of
[colour pairs](COLOUR_PAIRS.md#an-atom-locates-the-unseen-endpoint).
An atom order with tight prefixes respecting released order exists
by refining the nested unions of the tight traces. Interleave this
scan with P. Charge fresh labels their c or z entries according to
which scan reaches them first. Each step covers q times its rank
increment by tightness and diminishing returns. A singly released
nonbad block partly seen saves at least one unit by strictness in
(1). Synchronise it immediately before its released atom in one
sweep and immediately after in the other. These synchronisations
are compatible because the single released labels of these blocks
occur in P order even in the actual input. Every failed block
saves a unit in at least one sweep. Each sweep saves at most
Σ(cᵢ−zᵢ)₊ = O(h).

## Form groups and choose a basis

For clarity the following are the changes to Sections 2 and 3 of
[pair atoms](PAIR_ATOMS.md). All hidden edges below join labels
in the same nonbad block. They form disjoint cliques of size at
most b. No special treatment of retired labels is needed.

* Use twelve independent uniform k-colourings. For each colour
  release its class and let each released label nominate its atom.
  Keep mutual nominations within a colouring and union the graphs.
  The degree is less than d = 12k by statement 2. Each colouring
  has expected total t of O(n/k). By statement 3 only O(kh) blocks
  with all colours distinct can fail to contribute their entire
  clique per colouring. The chance a given block has a collision
  in every colouring is at most (binom(b,2)/k)¹². Thus the expected
  number of missing hidden edges is O(kh + n/k¹²).
* Release isolated marks of probability 1/(4d) in this graph.
  Only missing hidden edges can contribute to t. Write W = h+n/k¹².
  We get E t = O(W). Encode counts by a product distribution giving
  each label probability k⁻¹² of deviating from f, uniform on its
  other q choices. Expected negative log mass is O(LW) by statement 1.
  In the uniform estimate of Section 1 of pair atoms one can omit
  the additive one by multiplying the log probability bound by the
  actual probabilities and summing. Entropy is at most expected
  negative log mass by Jensen's inequality.
* For fixed counts the labels in atoms larger than K = 2d obey
  the same nonedge matching test, hence number O(k⁴ L W) in
  expectation. For split nonbad blocks use one endpoint per block,
  requiring it marked and all block mates and its neighbours unmarked.
  For bounded b this has probability Ω(1/k). Thin to an independent
  subfamily of at least a constant times 1/k² of the blocks by
  disjointness of the coin sets. At most O(h) successes are possible
  by statement 3. The same exponential moment estimate gives
  O(k³ L W) split blocks in expectation.
* Keep the small atoms as groups. Put large-atom labels in singleton
  groups and set them aside. Independently release at most one
  label per small atom with marginal probability 1/K each, none
  from large atoms. Then E t = O(k L W) by the split-block bound.
  The expected negative log mass for the new vector is O(k L² W).
  Choose a fixed decomposition and its first basis B. For a matching
  of improving exchanges between small groups, retain at least
  1/(2K) of the edges disjoint even in their groups. Each can be
  detected independently with probability 1/K², forbidden by
  statement 2. The same conditional estimate bounds expected matching
  size by O(k⁴ L² W). Thus there exists a cover Z of cross-group
  improving exchanges of expected size O(k⁴ L² W), including all
  set-aside labels.

## Recover hidden local rank functions

Let N be the sum of group minors obtained by freezing B outside
each group. By [localisation](PAIR_ATOMS.md#4-what-the-reference-basis-lets-us-compute)
greedy in N differs from M on at most 4|Z| bits. Consider small
groups made up entirely of whole nonbad blocks. Each other small group contains a bad label or part of a split
block. There are at most O(h) plus b times the number of split blocks
such groups.

For each of the groups under consideration we want the N answers
to match the M answers in **grouped order**, for every permutation
inside its blocks. Choose one arbitrary permutation per such block.
Apply it to the actual positions occupied by its labels too. Only
the order-deletion labels outside the block can separate its positions.
To handle this detail enlarge Z by those deletion labels. Cross-group
comparisons outside the enlarged cover have not changed. The permuted
actual and permuted grouped orders still agree after the deletions.
Consequently N and M in the permuted grouped order differ by at
most 4(|Z|+h)+4h bits, by localisation and
[inversion matching](../exchanges/INVERSION_MATCH.md) in each matroid.

The N answer in a group depends only on that group's choices. The
grouped M answer on each block comes from its original slice and
depends only on that block's choices. Thus we can **simultaneously**
choose one damaging permutation profile in every group where any
profile fails. Only O(|Z|+h) groups can fail. This argument uses no
comparisons.

In each surviving group the hidden block rank functions are reproduced
exactly by the corresponding successive slices of its N summand.
Indeed to evaluate rank on a subset of a block place it first within
that block and count its greedy winners. Hence (1) holds with f in
that summand. Then f is feasible there by concatenating local bases.
Whole block prefixes are tight. No tight set splits a block, by
intersecting it with the prefix through the block and adjoining the
preceding prefix, contradicting (1). Thus the tight atoms identify
the blocks.

The order of these atoms is unnecessary. For atom X intersect all
tight sets containing X and remove X to obtain U. This U is tight.
Indeed intersect the smallest containing set with the hidden prefix
before X. The resulting set is exactly U. It lies in the actual
preceding prefix V within the group. The rank gain of X over U and V
is the same, f(X)/q, by tightness. Diminishing returns first on S ⊆ X
and then on X−S forces equality of the gains of S too.
[Lean](../../LinearMatroid/BlockAtoms.lean) proves this last step from
the rank axioms. It gives the desired rank function by contracting U.

Run this unweighted decoding on each small group. Skip malformed
groups or atoms larger than b and use arbitrary bits there. Sort
only within the recovered atoms of size at most b and run local
greedy. Restore arbitrary predictions on set-aside labels.
The expected errors against grouped order are O(k⁵ L² W) since
each failing group costs at most K errors. Moving back to the actual
order adds at most 2h. Sparse repair finishes exactly. Adding the
release costs proves (2). The algorithm and probability estimates
are written proofs.
