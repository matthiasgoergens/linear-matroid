# When many projections keep picking the same winners

[Widening count bands](../repair/COUNT_BANDS.md) removes the log factor in the dense batch volume (2), with a cubic logarithm in extra comparisons.

Take a batch of matroids on subsets of n keys in one unknown strict
order. Each key appears at most once per row (matroid). We want all
the minimum bases. Let R be the sum of their ranks. Count comparisons
outside ordinary exact matroid calls and the total number of elements
sent to those calls separately, as in [row sampling](ROW_SKETCH.md).
Other work is free. All bounds are in expectation for each fixed order.

**Theorem.** Suppose R ≤ n and we have an upper bound U in [1,n] on
the number of distinct winners across the batch. We can obtain every
answer using

    O(n) extra comparisons,
    O(√(nU) log₂(2+n/U)) total ordinary input size.               (1)

The union need only be small on the actual order. We do not assume
it stays small on random restrictions, or even that we know any
members. The algorithm remains correct for an underestimate. For
random inputs to the reduction it suffices to bound the **expected**
union size, as detailed below.

For example with H = 1 + log* n and L = ⌈H log₂²(2H)⌉, the
[ordinary solver](../general/FLOOD.md) gives expected **linear comparisons**
if U = O(n/(L log₂(2L))²). Every paid instance has size at most
polynomial in n, as checked below. More generally, if U = o(n),
we can make the recursive bill o(n). Previous [union filtering](../projections/BATCH_REPAIR.md)
allows unbounded total rank but charges for sorting and requires
control on restrictions.

The proof uses two levels of sampling entire rows. The first finds
a pool where most wins occur. The second estimates how often each
key wins inside a dense batch. At neither level do we need a
representative order of the winners.

## 1. Dense batches

We first improve the high-rank end of the row sampling bound. Write
u for the number of available keys, V for total ground size, and
take empty problems to cost zero. We can solve a batch using

    O(u log₂⁴(2+V/u)) extra comparisons,
    O(√(uV) log₂(2+V/u)) ordinary volume.                        (2)

Pay V directly for V ≤ 4u. Otherwise sample rows independently with
probability 1/2, solve that subbatch **by the same method**, and
double each winning count. As in [the sketch](ROW_SKETCH.md#first-compress-a-batch-of-v-incidences),
clip to multiplicity and predict prefixes of symmetric copies.
A key winning m times has mean squared error at most m. Hence the
expected symmetric difference k on copies is at most √(uV) by
Cauchy–Schwarz. Exact counts determine every row answer by uniqueness.

On the symmetric matroid of at most V occurrences use the
[repair square](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
to height h least with D_h = 2^(2^h) ≥ t = ⌈√(V/u)⌉. Pay for the
remaining instances directly. The expected terminal volume is

    O(V/t + (1+log₂ t) E k).

Indeed in the cited calculation give zero cost to internal filters
and price leaves at t/2 per occurrence, then divide the resulting
bound by t/2. This yields the volume in (2) for this correction.
Every internal square uses O(u log₂(2+V/u)) expected comparisons
by [sparse maxima](SPARSE_MAXIMA.md) on the support tests, resolving
same-key ties publicly. There are O(4^h) = O(log₂²(2+V/u)) squares.

Along the chain of recursive half-row samples let V_i be volume at
depth i, zero after stopping. Then V_i ≤ V and E V_i ≤ V/2^i.
The volume bound sums geometrically by Jensen. The expected number
of correction stages is O(log₂(2+V/u)) by summing
min(1,V/(4u 2^i)), giving the fourth logarithm in (2).

**Replace V by R in both lines of (2).** Use the shared half-key
restrictions of [row sampling](ROW_SKETCH.md#from-incidence-count-to-rank)
and (2) after each filter. At depth j the expected available keys
are at most a = u/2^j and the expected retained volume at most b = 2R.
All survivors are from the original rows. The filter has at most
that retained volume in incorrect guesses.

For clarity, for random key and volume counts x,y with these mean
bounds, one may substitute a,b in both expressions up to constants.
For positive counts set z = (y/b)/(x/a). Then

    log₂(2+y/x) ≤ log₂(2+b/a) + log₂⁺ z.

In the first expression use (log₂⁺ z)⁴ = O(z), and in the second
√z log₂⁺ z = O(z) and E√(xy) ≤ √(ab). Zero counts cause no issue.
Summing works since each logarithm grows at most additively by j
while a and √a decay geometrically. This also pays for the filters.

## 2. Correct a batch with few wrong occurrence bits

Let A count proposed winning occurrences, k the total symmetric
difference from truth. For any integer t ≥ 2 we can repair using

    O(n+A + t log₂(2t) k) extra comparisons,
    O((n+A)/t + log₂(2t) k) ordinary volume.                    (3)

Here is the accounting detail needed for a batch of arbitrarily
large ground size. Use the [joint square](../repair/JOINT_REPAIR.md) with
one rate-p sample of keys, shared across all rows. Keep the rows
separate within each of the three child batches. Use mass

    N = number of available keys + number of proposed wins.

If S is the sample, A_S its proposed wins and v the total survivor
occurrences over all four arrows, then total child mass is at most

    2(|S|+A_S) + 2v.

For keys this is the joint square bound. For proposals, the first
corner uses A_S, and the vertical middle child uses at most A_S.
Each remaining live proposal in the horizontal middle or final child
survived the incoming row filter. Hence expected child mass is at most
2pN + 4k/p. Total child errors are at most 2k pointwise and the
filters cost O(N+2k/p) in expectation.

At height zero use [row sampling](ROW_SKETCH.md) with its parameters
h = 0, s = 1. The sum of ranks is at most A+k, so both overhead and
ordinary input size are O(N+k). Charge comparisons plus t times
ordinary input size. In suitable constant units this leaf costs at
most tN/2 + 2tk. With error variable 2k, all three bounds above
fit [joint repair's recurrence](../repair/JOINT_REPAIR.md#terminal-cost-and-recurrence)
at height least with D_h ≥ t. Separating the two terms proves (3).

## 3. Discover the pool

Set t = max(2,⌈√(n/U)⌉). Sample each whole row at rate 1/t. Solve
these rows by [row sampling](ROW_SKETCH.md) with its h = ⌈log₂ t⌉,
s = 1. This costs O(n) comparisons outside O((n/t) log₂(2t))
ordinary volume, since the expected sampled rank is R/t.

Let C be the union of the sampled answers. Solve **every row
restricted to C** using Section 1 with rank at most R in total.
Since |C| ≤ U this fits (1), by the substitution estimate with
a = U, b = n and U log₂⁴(2+n/U) = O(n).

Use these restricted answers as predictions. Every true winner in
C persists on restriction, and rank can only decrease. Consequently
k is at most twice the number of winning occurrences outside C.
For a key winning m times the expected missed multiplicity is

    m(1−1/t)^m ≤ t (1−(1−1/t)^m).

This follows by summing the geometric series. Thus E k ≤ 2t E|C|.
One could apply (3) with parameter t, but its stated overhead would
then include an unwanted logarithm. Instead use

    t' = max(2, ⌈t/log₂(2t)⌉).

Now t' log₂(2t') E k = O(t² U) = O(n), while n/t' and
log₂(2t') E k are both O(√(nU) log₂(2+n/U)). Since A ≤ R,
this proves (1). The calculation used only E|C| ≤ U. Even a
bound on the expected sampled union at the specified rate suffices.

Discard zero-rank rows at the start. There are then at most n rows,
each with at most n keys. Each joint child batch at most doubles
the number of rows at a step, for O(log log(2+n)) steps. Neither
key thinning nor sampling rows enlarges the batch, and symmetric
copies have at most one element per incidence before correction.
This justifies the polynomial bound on individual paid instances.

## What this buys for projections

For any partition of a reference basis into colours, project onto
each colour by contracting all other rows. Total rank equals the
original rank, regardless of the number of colours. If their union
is small, (1) makes **the whole table** cheap in recursive volume,
even for an adversarial partition. For random colours the
[training argument](../projections/CROSS_RELEASE.md) gives a complementary way
to profit from a large union. We still need a way of converting
the information in a highly overlapping table into many decisions
on the original instance. In a uniform matroid the answers may
all coincide and reveal only a short initial segment.

[Lean](../../LinearMatroid/UnionCharge.lean) checks the unseen multiplicity
inequality, mass arithmetic and extraction of the two bounds from
the existing joint recurrence. The reductions and asymptotic sums
are written proofs. The [pool test](../../scripts/check_union_charge.py) enumerates
training masks and the [joint test](../../scripts/check_joint_repair.py) checks
the added mass and rank inequalities using direct rank filters.
