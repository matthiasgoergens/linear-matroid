# Repeating a union of small projections

Fix a basis B of r rows. Minimise in a strict order. Write F(J) for
the free greedy winners after contracting B − J, including released
rows as candidates. It is increasing in J and |F(J)| = |J|. Let

    U_t = ⋃_{|J|≤t} F(J).

The [two-row solver](TABLE_ROUTE.md) computes U₂. To keep going
with the old reference rows, we would like **one** D with F(D)=U₂.
Then contract U₂ and retain B − D as the new reference basis.

* Such a D can be found in expected O(n) comparisons whenever no
  more than three rows have the same singleton answer. This includes
  hidden prefix width three. Four already fails on two binary bases.
* At width two this can be repeated. After k rounds the certified
  set contains **all** winners with a release of size less than 3^k.
  The algorithm uses expected O(kn) comparisons, even though the
  number of possible releases grows much faster. It never has to
  identify the hidden prefix classes.
* For arbitrary matroids, one pair batch has the incidence bound
  below. Also, width two is equivalent to a condition purely on
  the outputs of the release map.

We use the [release witnesses](RELEASE_WITNESS.md). For each global
winner x, let Pₓ be its strict cheaper prefix. An explanation is a
minimal row set spanning x together with Pₓ. A minimal release for
x is a minimal J with x in F(J). It hits every explanation, and
conversely the explanations are precisely the minimal sets hitting
every minimal release. This follows directly by complementing the
greedy test. Width is the maximum size of any explanation.

## Combining the answers

Group the rows by their singleton answer w. If i,j belong to
different groups then F({i,j}) consists of their two answers.
Within a group the pair returns w and one other label y.
Call y extra if it is outside U₁. Assign each distinct extra to
one group and pair witnessing it. For a group of size s at most
s−1 extras can be assigned, since the whole group returns s labels
including w. Choose rows in that group as follows.

* No assignment. Choose any one row.
* One assignment. Choose its witnessing pair.
* Two assignments. Choose all three rows.

This exhausts the cases when s ≤ 3. The union D of chosen rows
returns all of U₂ by monotonicity, and |D| = |U₂| proves equality.
To implement this, obtain all singleton answers by shared minima.
For each intragroup pair ask for the cheapest label independent
of w after contracting all complementary rows. These sets are
determined without further comparisons once w is known. There
are at most r such pairs, so a second shared minima call suffices.
Use parallel copies for row candidates as in the earlier algorithm.
The algorithm can detect oversized groups after its first call.

### The comparison information survives

More generally suppose we have any D and W=F(D). Then B − D is a
basis after contracting W. For every subset J of these remaining
rows the new release answer is exactly

    F(D ∪ J) − W.                                             (1)

Indeed all of W still wins there, and contracting winners preserves
the other decisions. In particular, for any remaining winner its
new minimal releases are the inclusion-minimal sets among the old
ones with D removed. Its new explanations are precisely the old
explanations disjoint from D. To see the latter, a subset T of the
remaining rows kills x exactly when x is absent from F(B − T),
by (1). This proves width cannot increase. It also explains why
one whole projection is useful.

Equivalently, for every true prefix P the rank function on the
retained rows after contracting P ∪ W is exactly the one after
contracting P. Add future members of W in increasing order. Each
raises rank even with all the retained rows present, because it
won with those rows forced. Apply the [prefix invariant](PREFIX_ROWS.md).
The argument remains valid if a second solver removes known losers
from the candidate list. A loser never wins a projection and can
be omitted from greedy scans while keeping its reference copy.

## Paying for the batch in arbitrary matroids

Choose **any** explanation Tₓ for each x in U₂. Then

    2r ≤ |U₁| + Σ_{x in U₂} |Tₓ|.                             (2)

Each row i must occur in the explanation for its singleton answer.
In each group at most one row can have no second occurrence. Indeed
a pair of such rows would fail to hit the explanation of its second
answer. Count incidences. Thus if every reported winner has even
one explanation of size at most d, |U₂| ≥ 2r/(d+1). For d=3 we
certify at least half the rank, and each group has size at most
three since the explanation of its answer contains the group.
Width three allows repetition by (1). The weaker hypothesis of
one short explanation per winner is only used for one batch.

## Recognising width two from the release map

The following properties are equivalent.

1. All explanations have size at most two.
2. For each output label its distinct minimal releases are pairwise
   disjoint.
3. On every face, meaning after any D as in (1), no three rows have
   the same singleton answer.

For 1 ⇒ 2 use the parallel-class description in [Release Witness](RELEASE_WITNESS.md).
A grounding is released by emptying the grounded class of contracted
rows. A merge is released by emptying either of the two classes.
Thus there are at most two minimal releases and they are disjoint.

For 2 ⇒ 3 disjointness persists by (1). Suppose three singleton
answers coincide at w. Each of the three pairs returns a second
label, for which the pair is a minimal release. These three labels
must be distinct since the pairs intersect. This forces four answers
on three rows. For 3 ⇒ 1 take a minimal explanation T for x and
release D=B − T. Then x is absent but releasing any one further
row brings it in, by minimality. This also proves in general that
width equals the largest singleton group on any face.

Equivalently each winner has **at most two** minimal releases, even
without assuming disjointness. Necessity was just proved. Conversely
passing to a face cannot increase the number of minimal releases,
so three common singleton answers are impossible.

## Why each surviving witness shrinks by three

At width two let J be **any** minimal release of an unreported x.
Every y in F(J) other than x has both its minimal releases inside J.
Indeed for every i in J, F(J−i) is exactly F(J)−x by counting.
A single minimal release inside J would contain a row indispensable
to y there, which is impossible. There are at most two in total.

Consequently every y common to F(J) and F(D) already belongs to
F(J ∩ D). Conversely inclusion is immediate. This intersection
identity only needs x absent from F(D). If F(D) contains U_t then
it contains the small-release union in the projection on J. That
projection has width at most two, since contracting complementary
rows makes the row matroid at each prefix a contraction of the old
one. The [sharp count](RELEASE_WITNESS.md#counting-large-parallel-classes)
therefore gives

    |J ∩ D| ≥ |J| − floor(|J|/(t+1)).

After the batch J − D still releases x. In particular the minimum
release size drops by a factor of at least three for t=2. Iterating
proves the claim. With only singleton batches the factor is two.
Unlike a bound on residual rank alone, this tells us *which* winners
are already certified. For example we obtain the full answer in
expected O(n log(2+a)) comparisons where a is the largest minimum
release size. No bound on a is supplied. Stop on reaching full rank.

The factor three is attained on disjoint three-row paths with path
sums first and identity rows last. The grounding needs three rows
initially and one after the pair batch. More generally take a
complete hierarchy merging triples by two successive binary merges
at each node, with a final grounding. At each scale, one row survives
from each bottom triple. The remaining merge history is the same
hierarchy one level shorter by (1), since each old release condition
just loses the dropped rows.

## Failure at four

Use eight binary coordinates, grouped into four pairs A,B,C,D.
Write a letter for the sum of its two unit vectors. In order take

    A+B, C+D, A+C, A, a, b, c, d,

where lower-case letters are the first units of the corresponding
pairs. Then present all eight reference units. The first eight form
a basis since the first four span all pair sums. Duplicate vectors
have distinct labels.

The two groups of four nominate A+B and C+D. Within a group,
rows from different pairs see A+C second. The two rows of any
one pair see its lower-case label second. Thus U₂ consists of seven
labels, omitting A from the first eight. To see a lower-case label
both its rows must be released, since the pair sum is already
spanned by the earlier four labels. To see all four requires all
eight rows. No single projection works.

The width is four. The first two explanations have size four and
after them either pair sum in each group can be explained by either
of two pairs of units. Explaining A+C requires one such pair from
each group. After A+C all four sums are equivalent modulo the
prefix, so a minimal explanation of A takes one pair. After A the
remaining nonloop classes are independent parallel pairs.

This example also rules out the weaker demand for a completing
row basis preserving every prefix rank. Immediately before the
lower-case labels every unit is a nonloop modulo the prefix, but
adding the seven winners grounds them all.

## Checks and limits

[Lean](../../LinearMatroid/ReleaseFold.lean) checks the future-winner
extension for prefix preservation, the exception argument for (2),
the group cases, the two-release intersection lemma, the triangle
contradiction and the numerical bounds. The release-map and
parallel-class proofs above are written arguments. Run
`python3 -B scripts/check_release_fold.py` to enumerate every release of the
obstruction and of 1,200 seeded binary examples, checking the
incidence bound, width criterion, applicable batches and witness
shrinkage. This does not establish general linear comparisons.
Even at width two the one-sided scan can still pay for all the
losers each round. For large witnesses the [earlier stopping
rule](PREFIX_ROWS.md#only-one-side-available) remains available.
