# Perfect exchange pairings along a chain of ideals

[Permanent splits](IDEAL_SPLIT.md) give perfect opposite-shore pairings using only unknown comparisons with O(log³(2d)) loss on all ideals of any matroid.

[Shared paths](FOREST_RIVALS.md) extend the distribution theorem to one laminar family and settle the worst loss for k families when exchanges are required.

Two orders U,V extend the comparisons P already known. Their greedy
minimum bases are B,C. Pair B − C with C − B, using only comparisons
still unknown. For an ideal A of P put

    s(A) = 2r(A) − |B ∩ A| − |C ∩ A|.

For **any one chain of ideals**, we get full coverage and factor one
on every matroid. There are two versions.

* One deterministic perfect matching splits at most s(A) pairs at
  every cut in the chain. Each pair is a feasible exchange at B or C.
* If every exchange must be feasible at B, one distribution on
  perfect matchings has expected splits at most s(A) simultaneously
  on the chain. For one cut, a deterministic matching suffices.

Taking P to be the intersection of U and V makes every pair an
inversion, oriented from its B endpoint to its C endpoint in U.
For smaller P only incomparability is promised. The chain is chosen
before the matching. [Arbitrary ideals](IDEAL_RIVALS.md) are a
different problem. Even for empty P a constant factor on all masks
is [impossible](UNIVERSAL_PAIRS.md#sharpness).

Contract common winners and delete common losers. Moving the common
winners first preserves both answers, and the residual fundamental
exchanges lift. Tracing A to this minor can only reduce each basis
deficit since contracted labels outside A add at most their number
to its rank. Hence work on complementary bases X,Y, the rows and
columns respectively.

## The short construction

Choose a third extension W of P having all the specified ideals as
prefixes. Order each successive difference topologically. Let Z be
its greedy basis. Use [feasible inversion matchings](../exchanges/EXCHANGE_PACKING.md)
from X to Z at X, and from Y to Z at Y.

These two lists together are perfect between X and Y. Indeed every
label outside Z occurs once as a source and every label inside Z
once as a destination, because X,Y partition the ground. No known
comparison reverses. At every prefix A of W a split edge must
**enter** A, since its destination precedes its source in W.
Consequently the split count is exactly

    2 |Z ∩ A| − |A| = 2r(A) − |A|

in the minor. It can be smaller for other matchings. For example
in rank two uniform on four labels, a two-element prefix with one
label from each shore can admit a matching entirely within sides
of the cut.

## Keeping all exchanges at the first basis

Here is a stronger weighted statement. Give labels nonnegative
integer scores c. Consider the fundamental exchanges xy at X,
x a row and y a column. We may forbid any that satisfy **both**

    x precedes y in V,     c(x) ≥ c(y).

There is a perfect matching on the remaining exchanges with

    Σ_pairs max(0,c(y)−c(x)) ≤ Σ_{j≥0} [r(Aⱼ) − |X ∩ Aⱼ|],    (1)
    Aⱼ = {z : c(z) > j}.

For the chain take c equal to the number of memberships, repeating
ideals according to arbitrary integer weights. Forbid all comparable
exchanges. Their orientation in U puts the row first, so both
conditions hold. At each cut the number split equals twice the
number entering from X outside to Y inside, plus |X ∩ A|−|Y ∩ A|.
Thus (1) gives the required weighted sum bound. Rational weights
follow by scaling and real weights by continuity. Finite minimax
then gives a single distribution for the entire chain.

### Proof of (1)

A feasible perfect matching exists by the inversion theorem at X.
By integral assignment duality it suffices to show, for every
nonnegative integer height h satisfying on every allowed edge

    h(y) ≤ h(x) + max(0,c(y)−c(x)),

that Σ_Y h − Σ_X h is at most the right side of (1). A common
shift makes both shores nonnegative without changing the objective.

At height k ≥ 1 contract the rows H with h(x) ≥ k and scan V.
At least |{y in Y : h(y) ≥ k}| − |H| high columns still win.
Contraction loses at most its rank in winners, since all free
winners persist in the uncontracted scan. Sum this lower bound
over k to get the dual objective.

To pay for these survivors define

    L(k,j) = H ∪ {x in X : c(x)+k ≤ h(x)+j}.

Use the same formula at k = 0, when all rows are included.
For a fixed k the sets increase with j, starting at H.

**Every surviving high y loses a win in some cell (k,j).**
In that cell scan only Aⱼ in V order, once over L(k,j) and once
over L(k,j+1). We count wins in the first scan lost in the second.

Indeed y initially wins even if the earlier labels are restricted
to A₀, provided c(y)>0. If no cell charges y, it keeps winning as
j increases up to c(y)−1, because moving to the next smaller A
removes predecessors. But at the end every row in its fundamental
support is present. A forbidden row precedes y and has score at
least c(y). An allowed row is in H or satisfies

    c(x)+k ≤ h(x)+c(y).

This contradicts winning. For c(y)=0 the same support argument
already contradicts surviving over H and the full earlier prefix.

**The charges telescope.** Write

    gⱼ(L) = r(L ∪ Aⱼ) − r(L ∪ (X ∩ Aⱼ)).

This decreases as L grows by diminishing returns. In one cell put
L = L(k,j), R = L(k,j+1). The count of lost wins is exactly

    [r(L ∪ Aⱼ) − r(L)] − [r(R ∪ Aⱼ) − r(R)] = gⱼ(L) − gⱼ(R).

The equality holds because the new rows R − L have score at most j
and all rows are independent. Now R ⊆ L(k−1,j). The count is thus
at most gⱼ(L(k,j)) − gⱼ(L(k−1,j)). Summing over k costs at most
gⱼ(∅) since gⱼ(X)=0. This is precisely the j term of (1).

## A comparison strategy with a hindsight score

Take any public candidate basis B and a graph of comparisons already
certified in its favour on fundamental exchanges. **B can have been
disproved elsewhere.** For the remaining exchanges choose nonnegative
integer scores c and a set Z of exceptions. Require c(x) ≥ c(y) on
the certified edges. Cover by Z every remaining edge with c(y) ≤ c(x).
Then the true optimum G satisfies

    |G − B| ≤ |Z| + Σ_{j≥0} [r(Aⱼ) − |B ∩ Aⱼ|].               (2)

Apply (1) after reducing B,G to complementary bases, using the
actual order for V. Forbid the certified edges. Each matched edge
either meets Z or costs at least one. The level deficits lift as
before. We may optimise the scores and Z after seeing the evidence.
After compressing the distinct scores to consecutive integers
starting at zero, no deficit sum increases, so the search is finite.

For example prepare a public menu of candidates with arbitrary
groups of favourable inequalities. Test all groups together by
[cell spanning](../batches/CELL_SPAN.md) on the reversed inequalities,
using coverage of groups. If q groups fail, this costs expected
O(n log₂(2+q/n)) comparisons, irrespective of the number passing.
Retain all passing evidence, minimise (2) over the menu and
[repair](../repair/SAMPLE_POTENTIAL.md) once. With minimum bill b
the total expected cost on that input is

    O(n log₂(2+q/n) + P(n)b),

where P(n) is the [repair multiplier](../repair/GUARD_WINDOWS.md).
This gives no universal bound on q or b. The new freedom is to
choose a chain after testing, and to let positive score differences
pay for missing comparisons collectively.

## Verification

[Lean](../../LinearMatroid/ChainRivals.lean) checks the splice on
complementary bases using the canonical inversion matching, including
uniqueness, reversal and the endpoint identity. The optional exchange
feasibility for that construction uses the written Hall argument.
For the fixed-basis theorem, `weighted` proves the full integer
height inequality from rank axioms, row independence, winning columns
and their support conditions. The passage through assignment duality,
minimax, the minor reduction and the algorithm are written proofs.

[The checker](../../scripts/check_chain_rivals.py) enumerates matchings
on 5,000 seeded binary examples. It also looks for failures of a
single deterministic fixed-basis matching for the entire chain.
None appeared in that run. The distribution theorem alone does
not settle that stronger question.
