# Repair a basis at the cost of a cover chosen in hindsight

[Local price windows](WINDOW_CUT.md) give exact repair at a different scale for each label, with a sharp formula for the effect of retiring correct decisions.

Minimise with public tie breaking. We know a partial comparison order P
and an arbitrary forecast basis B. Let G be the initial
[possible-exchange graph](../exchanges/SWAP_COMPONENTS.md). Only weight
comparisons count. For a true cheap prefix I define

    d(I) = r(I) − |B ∩ I|.

For a label x let h(x) be the larger of d immediately before and
immediately after x. These prices are hidden from the algorithm.

**Theorem.** One Las Vegas algorithm has both expected comparison
bounds on every input, with V the nonisolated vertices of G.

* O(min over vertex covers W of G of Σ_{x in W} (1+h(x))).
* O(|V| + max over matchings J of G of Σ_{xy in J} min(h(x),h(y))).

In particular it suffices to have a cover with bounded **average**
adjacent deficit to get expected linear comparisons in its size,
even if there are exponentially many outside labels. For the second
bound it suffices that no matching can pack more than linear total
weight. An edge is expensive there only if **both** endpoints are.
Neither the cover nor the prices need to be found. On arbitrary
matroids it would suffice to prepare such a transcript and forecast
with expected linear cost and expected linear matching weight.

The algorithm combines [prefix repair](PREFIX_REPAIR.md) with
[small certificates](../exchanges/CELL_STARS.md). Two issues matter.
A repair might invalidate the forecast as an attainable answer.
Also a vertex whose price has run out must actually be tested
before we can charge its retirement.

## Normalise any forecast without comparisons

For every basis B there is a greedy answer C on some extension of P
such that |C ∩ I| ≥ |B ∩ I| for **every** P-ideal I.

Add the fundamental arcs b → x for b in B, x outside B and B−b+x
a basis. If the union with the strict, transitively closed P has
no directed cycle, a topological order realises B. Otherwise take
a cycle with the fewest fundamental steps, treating an arc already
in P as public. Compress each intervening public path. The cycle
alternates

    bᵢ → xᵢ <_P bᵢ₊₁

with indices read cyclically. Use a simple cycle. No bᵢ can exchange
with xⱼ for j distinct from i. Such an arc followed around the cycle
back to bᵢ would use fewer fundamental steps.

Replace all the b's simultaneously by the x's. Indeed the hyperplane
spanned by B−bᵢ contains every retained label and all the other x's
but excludes xᵢ. Thus every insertion raises rank in any insertion
order. Pair each inserted xᵢ with the removed bᵢ₊₁ for counting.
Each ideal's count weakly increases, and the sum of positions in
any fixed public extension strictly decreases. Repeating terminates.
Equivalently one can enumerate compatible answers and check ideal
counts. This also characterises attainable bases as the undominated
ones for these ideal counts, since a realising chain of prefixes
already attains every rank along that chain.

## One round

Normalise the current basis against the current transcript. Keep
all labels in the original matroid throughout. Take **any maximal
matching** of the current possible-exchange graph. If empty, return
the answer of any legal order. Let W be its endpoints, a vertex
cover. At the normalised basis C form Z by closing the public order
and the fundamental arcs. Form S from W and the endpoints of all
new Hasse edges of Z. The [star lemma](../exchanges/CELL_STARS.md)
gives |S| ≤ 2|W|.

1. For each b in C ∩ S nominate the cheapest of itself and its
   **fundamental** alternatives in S. For each distinct nominee
   remove the dearest row nominating it and insert the nominee.
   This gives the next forecast. These local nominees need not
   be global winners.
2. Using the same old Z, test every w in W for an inverted **transitive**
   pair in Z on S, oriented from C to its complement. A basis label
   tests the cheapest such target, a nonbasis label the dearest
   such source. Empty sets pass. Retain all comparisons.
3. Repeat with the new transcript and forecast.

By [batched set extrema](../../THEORY.md#verification-and-sampling)
the conditional expected cost is O(|W|). The first tests require
actual exchanges for feasibility. The second tests detect conflicts
through paths. No spanning forest or comparisons on the full
outside set are needed.

**Progress.** The first update is ordinary parallel prefix repair
in the minor on S freezing everything else according to C. Its
fundamental graph is induced from C. In particular it gives a basis.
Every replacement goes weakly earlier in the true order. For any
deficient true prefix I some fundamental arc goes from outside I
into I, since otherwise C ∩ I spans I. Follow a Hasse path for
that arc. A step entering I cannot be public and is therefore
fundamental with both ends in S. Its row nominates into I. The
dearest representative for that nominee is also outside I. Thus
**every positive deficit decreases by at least one**, including
at thresholds outside S. Normalisation preserves these gains since
each true prefix remains a legal ideal.

**Retirement.** Passing the second test fixes w to its old bit
on every extension of the new transcript. Indeed any improving
fundamental arc incident to w has a compressed inverted pair still
incident to w by the [endpoint argument](../exchanges/CONE_SPLIT.md).
Without an improving incident arc the fundamental cocircuit or
circuit test fixes the bit. Hence w is isolated forever.
If the test fails, the true prefix immediately before w for a
source, or through w for a target, violates Z. Such a prefix
has positive deficit by the same fundamental support criterion.

## Accounting

Number rounds from zero. At round t each deficit is at most its
initial value minus t, clipped at zero. A tested vertex x with
h(x) ≤ t therefore retires in that round. It can be tested at
most h(x)+1 times in total, even with skipped rounds. Termination
also follows, since beyond the largest price every matching
edge loses both endpoints and the matching is maximal.

Fix any cover of the **initial** graph. Each matched edge in every
round touches this cover since possible exchanges only disappear.
Charge the edge to such an endpoint. No endpoint receives two
charges in one round. The visit bound gives the first theorem.
Simply testing a minimum cover each round would not justify this
argument, since it might omit the endpoint we want to charge.

For the second bound charge every edge having an endpoint with
h ≤ t to that retiring endpoint. This costs at most |V| overall.
The remaining edges form a matching among edges of weight
min(h(x),h(y)) > t. For analysis only, greedily take a matching
J in decreasing weight order in the initial graph. Its edges above
each threshold form a maximal matching above that threshold, so
the remaining round-t matching has at most twice as many edges.
Summing the thresholds charges at most twice the weight of J.
Both accounting arguments hold pathwise. Conditional expected
round costs then give the comparison bounds.

## Scope and checks

For example, let W be a basis of a uniform rank-m matroid with
one outside label after each prescribed (m−1)-subset of W. W is
a cover because the prerequisites of any two outsiders span.
Forecast W. Every prefix deficit is at most one, since any prefix
including an outsider already has m−1 basis labels. The first bound
gives O(m) comparisons. Conversely with no public information and
the expensive half forecast in a balanced uniform matroid both
prices can be quadratic. Finding a sufficiently good preparation
for general matroids remains open.

[Lean](../../LinearMatroid/CoverRepair.lean) checks simultaneous
insertion given private hyperplanes, the compressed gain from a
violated path, the visit cap and the sum of cover charges. The
shortest-cycle argument, choice of tests and weighted matching
analysis are written proofs. The [finite checker](../../scripts/check_cover_repair.py)
enumerates all compatible orders for 160 seeded five-label rank
tables, checks normalisation for every basis, and simulates the
matching algorithm with both price bounds. It records only the
inequalities needed to certify the extrema. The checker also exercises
cycles of lengths two, three and four on parallel pairs with public
comparisons running from each outsider to the next basis label.
