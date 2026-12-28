# A fixed staircase is enough to capture the general comparison problem

[Certifying winners from a nearby exchange graph](INTERFACE_CORNERS.md)
gives deterministic linear comparisons for arbitrary matroids within
bounded rank error of a bounded-interface submodular table tree.
The two optimal bases may be disjoint.

[Binary staircase approximation](LINE_STAIRCASE.md) requires
rank error of order at least √n. At this scale even triangular
matrices with every transversal a basis capture arbitrary binary
matroid optimisation.

Write Q(M) for the least worst-input expected number of weight comparisons
of an exact Las Vegas solver on M. Let

    C(d) = max Q(M)/|M| over 1 ≤ |M| ≤ d.

Use free structural computation and public tie breaks. On n = 2s labels
in a **fixed layout**, the staircase S has quota i on the first 2i labels
for 1 ≤ i ≤ s. The weight order is unrelated to this layout. Let S[d]
raise every quota by d except the final size cap s.

**Theorem.** For integers d ≥ 1, the worst comparison rate Q(N)/n over
all even sizes and matroids in the rank sandwich

    r_S(X) ≤ r_N(X) ≤ r_{S[d]}(X)   for every subset X           (1)

is Θ(1+C(d)), with absolute constants. The lower bound persists if

* N has the **largest possible connectivity** under (1), in the sense
  that every cut has λ(X) ≥ min(|X|, n−|X|, 2d+1),
* the rank of **every layout prefix** equals its rank in S[d], and
* n is required to exceed any prescribed threshold depending on d.

In particular any nondecreasing unbounded allowed error d(n), however
slowly growing, suffices to make a uniform linear bound on the sandwich
equivalent to a uniform linear bound on all matroids. In fact the
supremum rates agree exactly for that promise, as shown below. This
does not establish a superlinear lower bound.

The rank of S on X is the minimum of i + |X outside the first 2i|
over 0 ≤ i ≤ s, by the prefix quota recurrence. Thus

    r_{S[d]}(X) = min(|X|, s, r_S(X)+d).

So (1) just says the rank never drops and rises by at most d anywhere.
Every such N comes with two explicit bases, the odd and even positions.
This contrasts with [shallow rank approximation](../interleavings/RANK_COLOURS.md),
where the predictor's own answer is already close. Here we bound the
cost of computing the **exact** answer, even on very tall trees.

## Upper bound for arbitrary quota trees

Suppose an arbitrary matroid N admits any laminar matroid J with

    −f ≤ r_N(X) − r_J(X) ≤ e   for all X.

Then exact optimisation costs expected O(n (1+C(max(1,2e+f))))
comparisons. There is no height factor. In particular using the
[general bound](../general/FLOOD.md) on the small instances gives
O(n H log²(2H)), with H = 1 + log* max(1,2e+f) instead of 1 + log* n.

Represent the quotas on a binary tree, using redundant uncapped
joins and singleton leaves as needed. For each subtree A and subset
P write X = P ∩ A, Y = P − A. Either

    r_J(P) = r_J(X)+r_J(Y)    or    r_J(P ∪ A) = r_J(P).

Indeed, if any proper ancestor on the path from A is saturated
in the bottom-up rank computation on P, adding the rest of A cannot
change the answer. Otherwise the path just adds sibling contributions,
and those additions remain uncapped on each of X,Y separately.

For the first alternative the cut connectivity in N restricted to P
is at most 2e+f by comparing the three ranks. For the second the
connectivity in N contracted by P is at most the remaining rank
of A, at most e+f. Thus the [split width](SPLIT_WIDTH.md) is at
most 2e+f along the tree. On a staircase use just the path of even
prefixes, with each pair split into leaves. On prefix cuts the first
alternative, if A is not spanned, has r_J(P) = r_J(X)+|Y|, saving e.
Singleton cuts have width zero since the singleton is either present
or absent in P. In (1) the resulting width is at most d.

For clarity, the [tree cutting proof](SPLIT_WIDTH.md#exact-solution-on-a-tree-of-bounded-cost)
works with any upper bound on the comparison rate of small matroids.
At width k ≥ 1 the cuts leave subcubic pieces of size below 256(k+1)
and cost at most n/24 misses in total. The local table solvers use
only minors on those private labels. Their rate is O(1+C(k)) since
a constant number of quantile selections partitions O(k) labels
into ordered pieces of size at most k. Solve each piece after
contracting its predecessors. Repair uses the same prediction
procedure on minors since split width does not increase. This yields
the claimed bound even if the sandwich itself is lost in a minor.

## Putting arbitrary problems between the staircases

Fix an arbitrary matroid M of size m ≤ d and rank r. We will construct
a matroid N of size

    n = 2mt + 2k,    k = 2d+1,

with Q(N) ≥ t Q(M) for every positive integer t. Three different
orders matter here. The layout specifies the staircase, the product
orders the factors, and the hard weight orders will solve each factor
separately.

**One packet.** Take M in direct sum with r loops and m−r coloops.
It has size 2m and rank m. Choose any basis of M. Lay out first
the pairs (loop, basis label), then (nonbasis label, coloop).
Every prefix of length j in this layout has rank floor(j/2).
In particular the first member of each later pair is already
spanned. Every subset loses at most m ranks relative to its size.

**The middle.** Join t copies in layout order by the
[matroid free product](../heaps/SELECTIVE_MELD.md). For ranks a,b of sets
in two consecutive factors of total left rank q and selected right
size y, the combined rank is min(a+y,q+b). Hence the middle rank
on a set T with portions Tᵢ is

    v(T) = min_i [(i−1)m + rᵢ(Tᵢ) + Σ_{j>i} |Tⱼ|].            (2)

With all earlier packets full and all later ones empty this is
(i−1)m + rᵢ(Tᵢ). Thus every middle layout prefix of length j still
has rank floor(j/2).

**The ends.** Use the [free padding construction](../lower-bounds/SHUFFLE_BARRIER.md#hiding-the-direct-sum-in-a-highly-connected-matroid)
with k leading labels C and k trailing labels D. For T the middle
portion of X the rank is

    r_N(X) = min(|X|, mt+k, k + v(T) + |X ∩ D|).               (3)

This is also a free product with a free left factor and a rank-zero
right factor. The loops and coloops used inside packets no longer
have that role in N.

## Check the promise on every subset

On a layout prefix of length j, (3) gives

    min(j, mt+k, d+ceil(j/2)).

In the middle this uses k + floor((j−k)/2) = d+ceil(j/2).
Outside the middle the cardinality or total cap applies.
These are precisely the S[d] prefix ranks. At every even cut 2i,
rank on an arbitrary subset is at most the prefix rank plus the
number selected outside the prefix. This proves the upper sandwich.

For the lower bound take any i in (2). Cut the staircase **one label
before** the start boundary of packet i, at layout length
k−1+2(i−1)m. At most one extra label is left before the packet.
Consequently

    r_S(X) ≤ d+(i−1)m + 1 + |Tᵢ| + Σ_{j>i} |Tⱼ| + |X ∩ D|
           ≤ k+(i−1)m + rᵢ(Tᵢ) + Σ_{j>i} |Tⱼ| + |X ∩ D|,

using |Tᵢ|−rᵢ(Tᵢ) ≤ m ≤ d. Minimise over i and use the two trivial
caps to obtain (1). This step uses no comparison of weights.

For complementary X,Y, applying the [padding inequality](../../LinearMatroid/ShuffleBarrier.lean)
to (3) gives λ(X) ≥ min(k,|X|,|Y|). To see sharpness, the first
2d+2 labels have rank at most 2d+1 by (1), so that cut has
connectivity at most 2d+1. Both sides have at least 2d+2 labels
in the construction. Thus N attains the strongest possible uniform
cut threshold, including on these highly unbalanced cuts.

## The comparison lower bound

In the **weight order** put C first, then whole packets successively,
then D. Inside each packet put M first and its dummy labels last.
By (3) contracting C and deleting D gives the middle exactly. By
(2) the greedy answer in each packet is its own greedy basis, so
the answer reveals all t independent solutions of M.

Draw each copy independently from a hardest prior for M. Fix every
other copy and simulate the solver, answering all comparisons outside
that copy for free. No cross comparison depends on its order. By
the [interval argument](CORE_PRODUCT.md) the expected internal
comparison cost is at least Q(M). Sum over copies to obtain the
lower bound. This does not require a direct-sum minor of N containing
the copies simultaneously. They are exposed in successive intervals.

Let t grow. This gives a rate at least C(d)/2 in the supremum by
choosing the maximising M. The additional constant follows from
connectedness, which requires at least n−1 comparisons. For an
arbitrary nondecreasing unbounded allowance d(n) choose d ≥ m first
and then take t large enough that d(n) ≥ d. The sharp connectivity
and prefix statements here refer to the chosen d.

## Removing even the factor two in the unbounded promise

For any fixed M take b copies of M ⊕ M* in direct sum within one
packet. Each copy of the pair has rank m on 2m labels. Add only
m loops and m coloops **in total**. Start by alternating initial
loops with basis members of the first pair. Then alternate nonbasis
members of one pair with basis members of the next, finishing with
nonbasis members of the last pair alternating with coloops.

Every prefix again has rank floor(j/2). Packet half-size is now
(b+1)m. Take d at least that large. All the preceding calculations
hold with this new half-size in place of m. The interval lower
bound is now 2bt Q(M) because duality preserves Q and all direct
summands can be given disjoint weight intervals. As t and b grow,
the rate approaches Q(M)/m. Taking the supremum over M proves the
exact equality of supremum rates for the unbounded promise. No
prior is required by the solver.

## A limitation over finite fields

Every matroid satisfying (1) already has a large uniform minor.
Take h = floor(s/2). Fix the odd labels in pairs h+1 through s.
Adjoin any h labels from a pool consisting of the first h odd labels
and h even labels from the later pairs. This is always an S-basis.
Up to pair h there is at most one choice per pair, and through any
pair i > h at most h pool members and i−h fixed labels are present.
It is therefore an N-basis too. Contract the fixed labels and restrict
to the pool to get U(h,2h).

For h ≥ 2 this has a U(2,h+2) contraction, which needs h+2 distinct
points on a projective line. A field of order q has only q+1 such
points. In particular the one-sided promise cannot hold for binary
matroids on eight or more labels. The upper bound for **two-sided**
rank approximation to a quota tree has no such restriction.

## Verification scope

[StaircaseRate.lean](../../LinearMatroid/StaircaseRate.lean) checks the
split arithmetic, recursive packet envelope bound for any number
of packets, exposure identities, prefix formula and sharp cut bound.
[ShuffleBarrier.lean](../../LinearMatroid/ShuffleBarrier.lean) checks
padding connectivity. The structural matroid arguments, comparison
reduction and complexity estimates are written proofs.

Run `python3 -B scripts/check_staircase_rate.py`. It checks 311,552 combinations
of middle subsets and padding counts on five small constructions,
including loops, coloops and a triangle. At fixed counts, putting
padding earliest and latest checks both extremes of staircase rank.
It also checks connectivity, all prefix ranks and recovery of each
packet under every internal order of its original matroid.
