# One training sample for a whole hierarchy

[Fresh training](FRESH_BLOCKS.md) proves the linear bound under this range hypothesis by changing samples at every scale. It bypasses the fixed-anchor list problem below.

Here is a reduction for arbitrary matroids. At every scale we need
shortlists of **external** winners. There exist lists with linear
expected total length under a cut condition below. Given covering
lists of that length and two training answers, we can find the optimum
in expected linear comparisons. We do not yet know how to produce
the lists at this cost. In particular their length counts labels
with multiplicity, not bits of advice.

## A conditional identity

Use the [block sampling notation](../sampling/BLOCK_SPONSOR.md). In one direction
F(A) releases the reference rows in A with **all** challengers available
and returns only free winners. Fix any old set A, allowed to cut through
blocks. Take fresh independent p-coins on the current partition, write T
for the union of heads and set S = A ∪ T. For every block i put

    Nᵢ = F(S ∪ i) − F(S),          Zᵢ = Nᵢ − i,
    h = Σᵢ |Zᵢ|,                  a = |F(S) − F(A) − T|.

Then

    p E h = E a ≤ E w(T),                                     (1)

where w is the [range of lifted counts across releases](RELEASE_RANGE.md).
All expectations can condition on A and the strict price order.
The subtraction of the old training answer is essential.

Indeed free winners persist as more rows are released. Thus
|Nᵢ| = |B ∩ (i − S)|. The certified winners are F(S) together with
the disjoint internal gains Nᵢ ∩ i. They miss exactly h full winners.
Let rᵢ = |B ∩ (i − A)| and let fᵢ count the gains **inside i**
from F(A) to F(S ∪ i). Then

    h = Σᵢ (rᵢ − fᵢ),            a = Σᵢ on heads (rᵢ − fᵢ).

The first follows by counting all certified gains over F(A), the
second by counting gains inside and outside T. Individual summands
may be negative. Neither rᵢ nor fᵢ depends on the coin of i.
This gives the equality. Outside T both training answers have
identical forced rows. Hence a is the increase of the lifted count
there, bounded by w(T). The reversed dual has the same range by
complementation.

## Use the same S everywhere

Take nested partitions into blocks of size at most 16^j at levels
j = 0,...,J, from singletons to one block. Suppose for each level
every union T of blocks satisfies

    w(T) ≤ C n / 4^j.

For instance group four dyadic levels at a time. A layout with
maximum release area O(n) has this property by the
[boundary count](../cuts/COLOUR_POOL.md#paying-for-the-probes-by-movement)
in both directions, since there are at most ceil(n/16^j) blocks.
One may use the mean range under the fresh coins instead.

Independently mark each block at level j with probability
pⱼ = δ / 2^j for any fixed 0 < δ < 1/2. Let S be the union of
**all** marks. Its expected size is at most 2δn. Train just once
in each polarity on S. At level j condition on all marks at other
levels, using their union as A in (1). Writing uⱼ for the number
of labels still unresolved by the two directions gives

    uⱼ = Σᵢ (|Zᵢ| + |Zᵢ*|),      E uⱼ ≤ 2 C n / (δ 2^j).

This equality is about counts. The lists can repeat the same label
many times. It does not identify their union with the unresolved set.
Thus even Σⱼ (j+1) E uⱼ is linear. In contrast to successive retraining,
both old training answers F(S) and F*(S) stay fixed.

## Reconstruction from covering lists

For each block and direction supply any list containing Zᵢ, possibly
with extra labels. Discard duplicates and labels outside the relevant
free ground set or already in the training answer. Process levels
bottom up. For the primal addition release S ∪ i, contract F(S),
keep the remaining internal elements and its external list, and
delete all other free labels. This preserves the optimum because
every omitted label loses. Do the same in the reversed dual.

Inside i every previously certified child winner still wins and
every previously certified child loser still loses. Indeed the
primal request releases all supporting rows and offers all
challengers. The dual request has the complementary property.
Contract and delete accordingly in each polarity, skipping labels
already fixed. No claim about a child decision **outside** i is
needed. Read off the new internal decisions and retain the training
decisions. The root gives the full answer.

With exact lists contract the listed winners too. Sorting just the
remaining internal labels costs O((j+1) u_{j−1}) at level j across
both directions, taking u_{−1}=n. For covering lists of total
length vⱼ at that level use [rank dispatch](../batches/LOCAL_CORE_BILL.md)
with the rate R there.

First contract the certified internal winners. The remaining ranks
sum to at most 2u_{j−1} + uⱼ, since every remaining true winner
is an unresolved internal label or an external gain. Each rank
is at most 16^j. Apply rank dispatch directly to these entire
remaining problems, giving

    O(vⱼ + (j+1)² (u_{j−1} + uⱼ))

expected comparisons since R(16^j) = O((j+1)²). This sums to
O(n + E Σⱼ vⱼ) for fixed C,δ. Training and list construction
are extra. The comparison count allows free structural work.

## A trap in generating the lists

Contract F(S) and try a cross-only test against external challengers,
omitting internal competition. Even zero original cut range need
not imply zero test cost in this projection. Take rows b,r and
challengers z=b+r, x=b over the binary field, in price order
z,b,x,r. Put b,r,z inside and x outside. The original cross test
retains both rows because b beats x. The reverse test has no rows.
Train with just b released, so z wins while r is forced.
After contracting z, the projected test on r versus x takes x.
In the real addition b is present and beats x. Disjoint copies
make this discrepancy linear. A bound on projected cross tests
therefore needs more than the original cut range alone.

[Lean](../../LinearMatroid/SharedAnchor.lean) checks the conditional
coin calculation given the payoff decomposition and pointwise
range inequality, the count subtraction and a geometric sum.
The matroid reduction and reconstruction are written proofs.
[Enumeration](../../scripts/check_shared_anchor.py) checks arbitrary old sets,
all fresh samples at p=1/4 and both directions on small binary
and Vámos examples, including persistence from singleton children.

## Removing the training oracle

In fact only a **list procedure** is needed. Here is a precise
sufficient condition. Keep the original hierarchy and reference
throughout. For any release on m > 0 remaining labels, intersect
the blocks with those labels. Start at the first level t with

    4^t ≥ n/m,

taking the root if necessary. Use levels t+j with independent rates
δ/2^j, for δ = 1/4096. Suppose that given the two exact training
answers a procedure returns covering lists with expected comparison
cost **plus** expected total length O(√(nm)), uniformly over these
releases. The expectation includes the marks for this call. Then
the original optimum costs expected O(n) comparisons. The procedure
may use the unweighted original instance. It must work without
being given the answers of larger calls.

Indeed the original absolute ranges still bound the projected
ranges. Every subrelease is an original release with the other
labels fixed to their reference bits, contributing a constant on
each cut. Thus E uⱼ ≤ 2 C m / (δ 2^j), also valid if t was capped
at the root since that cut has range zero. The blocks now have
size at most 16^(t+j). Repeating the reconstruction with rate
O((1+t+j)²) costs O(m(1+t)²) beyond list lengths. This is
O(√(nm)) because (1+log x)² = O(√x) for x ≥ 1.

For training in one polarity let R be the released rows in S,
so E |R| ≤ 2δm. Independently retain each challenger with
probability q = 1/64. Recursively solve the release of R and
these sampled challengers. Filter all challengers against this
answer, retaining those not spanned by strictly cheaper winners.
The [shared filter](../batches/GROUP_REPORT.md#a-linear-filter-for-many-matroids)
takes expected O(m) comparisons here. Conditional on R the expected
retained count is at most |R|/q. Each challenger's eligibility
ignores its own coin, and eligible heads are sampled winners.
Every full training winner among challengers survives. Recursively
solve on R and the retained challengers, keeping **all** R even
if some are known to lose. Both calls are original releases.
For dual training use the same rule and implement recursive dual
calls by complementing answers to original primal releases.

Across the four children of sizes mᵢ the expected sum is at most

    2m (q + 4δ + 2δ/q) < m/8.

Here we have even allowed m challengers in each direction.
By Cauchy–Schwarz and Jensen the expected sum of √(nmᵢ) is at
most √(nm/2). Empty calls cost nothing. For a formal termination
argument, imagine drawing the recursion tree using the true
sample answers. Expected nonempty population at depth d is at
most m/8^d, so this tree is finite almost surely. Executing it
bottom up in dependency order returns exactly those answers.
Fresh randomness at each child justifies conditioning on its input.
Summing the geometric comparison bills proves the assertion.

Thus the open step in this reduction is finding **covering lists
on releases**, even allowing the larger per-label budget in small
recursive calls. The theorem also needs a hierarchy with the stated
range decay. We do not have such hierarchies for arbitrary orders.

[One batched filter](ANCHOR_FILTER.md) gives a list algorithm with
a sensitivity-dependent comparison bound. Thinning the projected
challengers can cause excessive reports even at zero original range.
