# How much of a sample must we sort?

[Block certificates](BLOCK_SANDWICH.md) give two explicit minors
per unordered block with small total rank difference, shared by
every completion of the transcript.

We can leave entire blocks unordered in the [sample conflict
algorithm](../prediction/CHAIN_CONFLICTS.md). The loss in the comparison argument
is a sum of **local ranks**. A large loss exhibits a sequence of
smaller matroids, each with two disjoint bases, inside the difference
between the two candidates.

Here is one algorithmic consequence. Consider a menu of L ≥ 2 bases
on n labels. For each ordered pair A,B put X = A − B, W = B − A.
Look for sequences of distinct rows x₁,…,xₚ in X and distinct
columns w₁,…,wₚ in W with

* A − xᵢ + wᵢ a basis for every i,
* A − xⱼ + wᵢ not a basis whenever j > i.

Let p be the maximum length over the menu. This is a triangular
submatrix of the exchange relation. It can be much smaller than
the maximum over the entire matroid.

**Theorem.** For each fixed ε > 0 we can reduce the menu to Hamming
diameter at most εn, retaining a listed optimum, in

    O_ε(n + log(2L) log(2+p))

deterministic comparisons. Structural search is free. In particular
log L = O(n/log(2+p)) suffices for linear comparison cost. The
[previous bound](../prediction/CHAIN_CONFLICTS.md) used n in place of p. A uniform
matroid has p = 1. In general p can be linear. The new bound does
not give a linear algorithm for unrestricted menus.

## One ordered pair, one direction

Select a sample S and partition it into ordered nonempty blocks.
Learn that every label of an earlier block is cheaper than every
label of a later block. Let b(y) denote the block of y in S.
Discard any candidate requiring an exchange backwards across blocks.
For the two remaining candidates contract C = A ∩ B and delete
everything outside A ∪ B. In this minor X and W are disjoint bases.
Use the exchanges in these bases, equivalently the original exchanges
between X and W.

Put T = X ∩ S. For each w in W take

    H(w) = latest block of a y in T with X − y + w a basis,
    L(w) = earliest block of a z in T with W − w + z a basis.

Use minus infinity for a missing H and plus infinity for a missing L.
Separate out

    K = {w : H(w) > L(w)},       Rᵢ = {w : H(w) = L(w) = i}.

Every w in K is outside S, since within S we would need
H(w) ≤ b(w) ≤ L(w). Such a w supplies an actual comparison.
A requires w after some member of block H, B requires it before
some member of block L. **The maximum of block L separates the
two instructions.** We need no order within either block.

## The cost of ties

In the two-basis minor write D = X − T, Tᵢ for the members of T
in block i and Pᵢ = D ∪ T₍<ᵢ₎. Define

    dᵢ = r(Pᵢ ∪ Rᵢ) − r(Pᵢ).

Take any basis Uᵢ of Rᵢ over Pᵢ, and let U be their union.
Then

    r(D ∪ U) = |D| + Σᵢ dᵢ,
    r(D ∪ U ∪ K) = |X|.

In particular the exact deficit |T| − Σᵢ dᵢ is the rank contributed
by strict conflicts over D ∪ U. We have at least that many distinct
votes. The same witness cannot be charged afresh at every block.

**Proof.** Each w of Rᵢ is spanned by Pᵢ ∪ Tᵢ, by its fundamental
support at X. Hence all the earlier U sets are spanned by Pᵢ.
Independence of Uᵢ over Pᵢ proves the first identity by induction.

For the second, start with D, U and K available. Inductively suppose
all of Pᵢ is spanned. To span z in Tᵢ it suffices to span every
w in its fundamental support at W. For each such w we have L(w) ≤ i.
If w is not in K, then H(w) ≤ L(w) ≤ i. For H(w) < i its entire
X support is already spanned. Otherwise H(w) = L(w) = i, and Uᵢ
spans it over Pᵢ. This proves the induction. ∎

For example, in the uniform rank-r matroid take disjoint bases,
sample all of X and none of W, and leave just one block. All r units
are local. Splitting into any two nonempty blocks makes all r units
strict votes. In the direct sum of r parallel pairs with the same
sample every split leaves all r units local. Even with singleton
blocks these equalities are local in this accounting. The original
chain test can compare directly with the singleton in that case.

## What a large local term forces

In the slice over Pᵢ the set Tᵢ is independent and spans Uᵢ. Thus
dᵢ ≤ |Tᵢ|. Complete Uᵢ to a basis with |Tᵢ| − dᵢ labels of Tᵢ.
Contract these completion labels. The remaining dᵢ rows and Uᵢ
are disjoint bases of the resulting restriction. These smaller
instances occur in sequence in one minor. Indeed contract D and all
completion labels, and delete unused columns. Later completion labels
are independent over the entire current prefix, since X is independent
and all columns through i are spanned by the rows through i. Thus
they leave each earlier slice unchanged. Each preceding slice is
spanned by its remaining rows.

There are at most p nonempty slices. For each positive dᵢ take one
w in Rᵢ and an X exchange partner in Tᵢ attaining H(w). There is no
partner in any later T block. These are precisely the triangular
sequences at the start of the note. Consequently for block size at
most s the total local cost in this direction is at most ps.
This estimate can be loose. We can calculate the actual ranks for
each pair without weight comparisons.

## The algorithm

For any pair with sample Hamming distance t, the two directions
together give at least t − 2ps strict votes at distinct off-sample
labels, since their voters belong to disjoint sets X and W.
Learn the maximum of every block. For a family of F pairs with
at least a > 0 votes each, some label receives at least aF/n votes.
Compare it with the median of its proposed block maxima. Either
answer refutes an endpoint of at least half those voting pairs,
by the [median rule](../prediction/CHAIN_CONFLICTS.md#use-the-median-vote).
For a cheaper reply the later votes lose A, for a dearer reply the
earlier votes lose B, including equality of indices in either case.
Discard refuted candidates. All designated pairs disappear within
1 + floor((2n/a) ln F) such comparisons, for initial F positive.

Assume 0 < ε < 1. Take h = ln(2L) and m = min(n,ceil(32h/ε)).
Choose m labels hitting every difference of size above εn in at
least εm/2 places. If m = n this is automatic. Otherwise the
[sampling estimate](../prediction/CHAIN_CONFLICTS.md#choosing-the-sample) and
a union bound give existence. Enumerate a suitable sample.

Use k = ceil(16p/ε) balanced ordered blocks if k < m. Repeated
linear selection at balanced block boundaries costs O(m log(2+k))
comparisons including all maxima. The largest block has size
s ≤ 2m/k, so 2ps ≤ εm/4. Each remaining far pair therefore has at
least εm/4 votes. The median stage costs O(nh/(εm) + 1) when m < n.
When m = n there are no off-sample voters, so all far pairs have
already disappeared. If k ≥ m sort the sample and use the original
chain rule, which has at least εm/2 votes per far pair. This proves
the theorem. The cases L ≤ 1 need no comparisons.

A practical distinction for the research programme is that a small
number of blocks can work even if p is large. After any partition,
one may run the vote algorithm only on pairs whose computed deficit
is large. Every remaining far pair then exhibits high total rank in
the slices above. Those slices depend on **both unknown alternatives**.
Solving them simultaneously on a linear budget remains open.

## Checks

[BlockConflicts.lean](../../LinearMatroid/BlockConflicts.lean) proves spanning
and the cardinality inequality from two disjoint bases in the list-rank
interface. It uses the proved exchange-partner lemma. K must contain
the strict witnesses and U must span each tied witness over its earlier
rows. The choice of U by local bases, the triangular extraction and
the algorithmic cost are written proofs.

[The checker](../../scripts/check_block_conflicts.py) tested 112,194 ordered pairs
in 500 small binary and uniform examples. It constructs the local
bases, checks both rank identities and tests both outcomes of the
median vote. Of 50,957 cases with T nonempty, 49,733 attained
|T| = |K| + Σᵢ dᵢ. In 42 cases neither term alone sufficed.
