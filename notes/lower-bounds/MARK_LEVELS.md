# Recovering one side of the short proofs after any transcript

[A common hidden deletion](COMMON_ERASURE.md) can have linear size
when the proofs use target-specific chains and blocks of linear total
length. Different guesses of the deletion can be combined.

[Hidden deletions](HIDDEN_PEEL.md) let even losers count towards the
short-proof target. Each label may have its own unknown bounded set
of blockers. Repeated searches recover progress despite shared blockers.

Minimise on an arbitrary matroid with n ≥ 1 labels in a strict order.
Suppose we have a transcript P of m comparisons. Call a winner covered
if at most d further true comparisons, together with P, suffice to
prove it wins. They can compare any labels. Write G for the minimum
basis and C for the covered winners.

**Theorem.** For fixed d ≥ 1 and 0 < ε < 1, in expected

    O_{d,ε}(n log₂(2+m/n))

additional comparisons we can return W such that on each input

    E |C − W| ≤ εn,          E |W − G| ≤ εn.

There is **no requirement on the losers**, on the overlap of the
proofs, or on any other completion of P. Reverse the order in the
dual for losses. A winner without a short proof may or may not be
returned. We do not identify C. Only weight comparisons are charged.

Previously [path halving](PATH_HALVING.md) allowed arbitrary P but
charged every label without a short proof as a possible mistake.
[One-sided tests](CONE_DELETION.md) needed a bound on overlap.
We use path halving to make the cost of overlap affordable. At an
expensive level we have very few keys to compare, even if we are
still considering every target.

## Why this matters

For the general linear comparison conjecture it now suffices, on
every input supplied as two disjoint bases, to make expected O(n)
comparisons after which **a positive fraction of winners in expectation
have constant-length proofs**. No advice about which ones, no need
to find their proofs, no promise on the other side. Indeed if
E |C| ≥ δn, the expected [noisy repair score](../certificates/NOISY.md) is at least
(δ−97ε)n. Choose ε = δ/194 and condition on the preparation, using
n log₂(2+m/n) = O(n+m). The converse is immediate by solving exactly.

For instance, prepare O(n) arbitrary sets. Suppose for δn winners
in expectation, the other elements of some cocircuit through the
winner are covered by d of these sets consisting entirely of dearer
labels. Find all set minima by [batched extrema](../../THEORY.md#verification-and-sampling).
Comparing those d minima with the target would suffice. The transcript
of a correct minimum computation proves the minimum precedes every
other member, since otherwise an extension could reverse them.
Thus **even unlimited overlap of the sets is fine**. We can also use
all intervals of unsorted lists of total length O(n), using their
Cartesian trees as in [cell probes](CELL_GATE.md), now without any
designated positions. This includes every node of a laminar tree by
listing the leaves in subtree order.

We have not established the required positive fraction for arbitrary
matroids.

## Which facts from path halving are needed?

Use inclusive reachability z ≤ₚ y in P and write ↑z for its upset.
At x list every set U of at most d endpoints for which

    F = ↑x ∪ ⋃_{z in U} ↑z,       r(E − F + x) > r(E − F).

A claim passes when every z in U is dearer than x. A passing claim
guarantees a win since all earlier labels are outside F. By
[redirection](REDIRECT.md#redirecting-arbitrary-certificates) the
targets with a passing claim are exactly C. Sets and ranks here are
unweighted. We may enumerate an enormous menu.

Run [path halving](PATH_HALVING.md#one-round) on P. Use its original
pair assignments, including equality. Here is the interface, with
L = log₂(2+m/n).

* Nested key sets Hᵢ start at E and have Nᵢ = floor(n/2^i) keys,
  stopping at level h before the size falls below one.
* Each pair z ≤ₚ y is assigned one level j. At that level a known
  image Aⱼ(z) in Hⱼ satisfies z ≤ Aⱼ(z) ≤ y in the real order.
  It is the **same image for every y** assigned there for z.
  At level zero A₀(z) = z.
* Put Rᵢ(z) = {y : z ≤ₚ y and the assigned level is at most i}.
  Let Dᵢ ≥ 1 be the maximum over y of the number of z with y in
  Rᵢ(z), raised to one if necessary. The
  [low-pair bound](PATH_HALVING.md#paying-for-low-pairs) gives
  log₂(1+Dᵢ) = O(i+L).

This costs expected O(nL) comparisons. We need neither the subsequent
two-sided search nor the extra local comparisons on low pairs.

## What a surviving claim remembers

A term retains its original claim, a subset S of its endpoints, and
one key g called its gate. Start with S = U and g = +∞. At entry
to level i, **all finite gates are in Hᵢ**. Say a term is good if
g and every label of S are dearer than x. We never have to test
goodness during the descent.

Maintain a common deletion set Z, initially empty. The algorithm
does not actually remove keys from the comparison problem. Our
invariant for every term whose gate is dearer than x is

    every earlier member of its original F lies in Z ∪ ⋃_{z in S} Rᵢ(z).

It holds initially since ↑x contains no earlier label. We will keep
only a few terms per target, trying to preserve the existence of
a good one. Its identity may change at every level.

## One level, from h down to zero

Fix a stage error e = ε / 2^(i+1) and mark probability q = e/Dᵢ.
Set

    t = ceil(q^(−d) ln(2/e)),    p = 1/(2dt),
    a = ceil(2 p^(−d) ln(2t/e)),     R = ta.

1. **Filter.** Make R independent random subsets of the endpoint
   labels, including each label independently with probability p.
   For each filter and target keep one term of largest g among
   those with S wholly inside the filter, if any. Take the union
   of these selections and discard everything else. One batch of
   set maxima suffices. Infinity and ties are handled structurally.
2. **Mark.** Independently mark each endpoint z with probability q,
   using the same marks for every target. Add Rᵢ(z) to Z for each
   marked z. In every retained term remove the marked endpoints
   from S.
3. **Fold.** Replace each retained g by the minimum of g and the
   Aᵢ(z) for remaining z in S having a pair assigned at level i.
   All finite inputs are in Hᵢ. Keep S for the next level.

At the end return x if some final g is dearer than x. Take a batched
maximum per target and make at most n direct tests. An empty menu
returns no. The residual sets R₋₁ are empty.

## False positives

If the new gate passes, the old one did. Each earlier member of F
previously accounted for by a marked endpoint is now in Z. For a
remaining endpoint a pair at level i cannot have an earlier second
member since x < Aᵢ(z) ≤ y. This proves the invariant at i−1.

Consequently every returned x outside Z wins on restriction to E−Z.
All surviving old winners still win, and rank cannot increase.
At most |G ∩ Z| new winners appear. Including returned losers inside
Z gives at most |G ∩ Z| + |Z − G| = |Z| false positives. Each label
is newly exposed to deletion with probability at most Dᵢq = e at
this level. Sum over labels and levels.

## Why a passing witness survives with high probability

Condition on the history entering the level and fix any one good
term w at x. Split the filters into t consecutive groups of a.
For analysis only we seek t selected terms with passing gates whose
sets of **actually cheap endpoints** are pairwise disjoint.

Before each group take the union B of the cheap endpoints of our
previous choices. It has size at most dt and is disjoint from S(w).
A fresh filter contains S(w) and avoids B with probability at least

    p^d (1−dtp) = p^d / 2.

Indeed the two conditions concern different labels. If this happens
then the maximum gate passes and its selected term avoids B too.
Use the first such success. Missing a group costs at most
exp(−a p^d/2) ≤ e/(2t) conditionally. Thus the t choices exist
except with probability at most e/2. Empty cheap sets are welcome.

Now expose the marks. For each chosen term the probability of marking
every cheap endpoint is at least q^d. These events are independent
because their cheap sets are disjoint. With failure probability at
most exp(−t q^d) ≤ e/2 some term has only dear endpoints left.
Its gate still passes after folding because Aᵢ(z) ≥ z.

This proves a conditional loss bound e whenever there was any good
term at entry. Union bound over the first loss of goodness for each
covered target and sum over targets. No independence across targets
is needed.

## Comparison bill

At level i, log₂(2+R) = O_{d,ε}(i+L). Filter membership involves
no key comparisons. Both the filter and fold batches have at most
nR requests on Nᵢ keys, so each costs in expectation

    O(Nᵢ log₂(2+nR/Nᵢ)) = O_{d,ε}(n 2^(−i) (i+L)).

Use fresh coins for each extrema algorithm conditional on its queries.
The sum is O_{d,ε}(nL). Crucially, we never compare n targets against
their gates at every level. A gate is carried down as a key, and only
the final answer needs a comparison with the target.

## Alternative to random filters

We can deterministically specify which gate maxima to retain given
the order of their keys. Group terms by residual arity r, set k = dt,
and give each endpoint a distinct integer ID. Represent a tail by
the tensor product of (1,z,…,z^k) over its r IDs in fixed order.
Scan gates in decreasing order and retain a linear basis of the
vectors, skipping dependent ones. To avoid any B of at most k IDs
apply the linear functional whose value is

    ∏_{z in S} ∏_{b in B} (z−b).

This is nonzero precisely on avoiding tails. A passing term avoiding
B must therefore have a retained term with at least as high a gate
avoiding B. The disjoint trials above now exist without filter error.

To avoid sorting, give each gate key all vectors at that key, and
take the dimension of the span of the vectors belonging to a set
of keys. This is monotone integer submodular of rank at most
(k+1)^r. [Ordered jumps](../batches/SPAN_BATCH.md#a-tool-for-small-budgets)
find the required bases within the same asymptotic comparison bound.
Process infinity first. This version still uses random marks.

## Verification scope

[Lean](../../LinearMatroid/MarkLevels.lean) proves the deletion invariant
step, final promotion, filter compatibility, freshness and rescue.
The [shared rank charge](../../LinearMatroid/ConeDeletion.lean) and
[path transfer lemmas](../../LinearMatroid/PathHalving.lean) are separate.
The stochastic bounds, global assembly, comparison count and alternative
linear algebra argument are written proofs.

[Level tests](../../scripts/check_mark_levels.py) exercise the algorithm on binary
matroids with a small filter budget. They use simple nested samples
for valid image inequalities, direct extrema and no degree guarantee.
[Kernel tests](../../scripts/check_mark_kernel.py) check the alternative representative
calculation and shared deletion on small menus. Neither measures the
comparison bound.
