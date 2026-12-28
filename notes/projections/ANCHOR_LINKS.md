# All short releases from sampled winners and their nominees

[One unordered pilot](UNORDERED_ANCHORS.md) suffices if we include three-row releases after contracting its answer.

[Randomising the pilot size](NOMINEE_GAPS.md) makes the extra cost of recovering the nominee order linear once the predecessor sets are known.

[Peeling at one cut](LINK_PEEL.md) left an exceptional set of rows.
Here we give each row its own cut. A single small projection and
its one-row extensions supply enough information to reconstruct
the relevant links at all these cuts. Five related projections
remove the exception completely for four-row witnesses.

There is a cost. We use some relative order information among
the reported winners. We do not have a linear-comparison algorithm
for the whole preparation.

## The reduction

Fix any rank-q matroid on n labels, a reference basis B and a
strict cheap-first order. F(T) is the free optimum after contracting
B − T. All remaining labels compete. Write Uₕ for the union of F(J)
over |J| ≤ h. Fix h ≥ 2.

Colour the rows independently and uniformly with m > h colours.
Use the first h+1 colour classes separately. For each such R obtain

1. C = F(R),
2. for each i outside R in B, the unique zᵢ in F(R+i) − C,
3. the relative order of distinct nominees zᵢ, and which members
   of C precede each distinct nominee.

Call the union of all C and all nominees W. These are true winners.
From these data alone, with **no further comparisons**, we can
construct a list of pairs E with

    E |E| ≤ (h+1)(h−1) m^(h−1) q

such that every inclusion-minimal release J of size 2 through h
for any winner outside W contains a listed pair. A singleton
release already returns a member of W. In particular

    U₄ ⊆ W ∪ ⋃_{e ∈ E, |D| ≤ 2} F(e ∪ D)                       (1)

at h = 4. For m = 5 the expected number of pairs is at most 1875q.
Only the list size is probabilistic. Coverage holds on every draw.
One can redraw independently until the size is at most twice the
bound, with at most two expected tries.

Thus **a linear-comparison implementation of this preparation**
would give the [group colouring](GROUP_COLOURS.md) progress guarantee
for U₄, extending the unconditional three-row result. It would
also suffice to find any list of comparable size and coverage,
without producing the intermediate data. This asks for a profitable
batch, not the exact four-row union.

## A row's first independent appearance

Use the row rank from the earlier note, at any prefix P,

    f_P(T) = r((B − T) ∪ P) − |B − T| = |F(T) ∩ P|.

It is a matroid rank. As P grows, each marginal on the rows can
only increase, by diminishing returns in the original matroid.
In particular

    f_P(R+i) − f_P(R) = [zᵢ ∈ P].

So zᵢ is exactly the first time i is outside the row span of R.
Finding all these labels given C is one [cocircuit minima batch](RELEASE_OVERLAP.md#the-algorithm).

Fix i outside R and write z = zᵢ. Let L be the unknown prefix
strictly before z. Call a row j eligible if j is outside R and
zⱼ ≥ z. This includes i. For **any** set A of eligible rows,
submodularity gives

    f_L(R ∪ A) = f_L(R).

Indeed the marginal of each j over R is zero. Set K = C ∩ L.
Since the greedy winners up to this cut preserve the prefix span
in the training projection, f_K(R) = f_L(R). Monotonicity gives

    f_K(R ∪ A) = f_L(R ∪ A).

In original ranks this says that K and L span the same space
after freezing B − (R ∪ A). The equality persists on restoring
any frozen rows and adjoining z. In particular, for every J ⊆ A,

    f_{K+z}(J) = f_{L+z}(J).                                  (2)

This is the reconstruction. It uses no ordering within K, no
information on the price of any unreported column, and no
representation over a field.

## How to select the pairs

At i list as links all sets D of at most h−1 other eligible rows
such that i is spanned by D under f_{K+z}. This is an unweighted
test. By (2) it is exact at the true prefix through z. No link
is empty since i is independent even over R there.

Take a maximal collection of disjoint links and pair i with every
member of their union. This hits every link. Repeat for each i.

For coverage take a minimal J winning x outside W. At least one
of our h+1 colour classes R misses J entirely. Choose i in J of
earliest nominee date z for that R. Then z < x. Indeed if all
nominees came later, at the prefix through x the rank on R ∪ J
would still equal that on R, by the same zero-marginal argument.
But F(R ∪ J) contains C and also x, a contradiction. Equality is
excluded by x outside W.

Now J consists of eligible rows. By [essentiality](LINK_PEEL.md#why-the-links-are-visible)
at the prefix through z, J − i is a link for i. Thus the list
contains a pair in J. This proof also works for row winners.

## Why the list is short despite the random dates

Fix i and k ≥ 1. Before sampling, consider the **last** prefix
where i has k disjoint nonempty spanning sets of size at most h−1
among the other rows. Use all rows for this definition, with no
eligibility condition. If no such prefix exists the algorithm
cannot choose k links at i.

Fix k witnesses at this last prefix. If the algorithm chooses at
least k links, the prefix through zᵢ is no later than that last
prefix. Since row marginals only increase, i is outside the span
of R even at the last prefix. Thus R contains none of the k fixed
witnesses. Each is included with probability at least m^(1−h)
and the events are independent within this one colour. Counting
zero links for a sampled row gives

    Pr[at least k chosen at i] ≤ (1 − m^(1−h))^k.

Sum the geometric tail, multiply by h−1 partners per link and
sum over rows and colours. No independence between colours is
needed. Applying the independence argument directly at the random
date zᵢ would be unjustified.

## Comparison accounting and a limitation

The first two data items can be obtained for each R with expected
O(n) overhead and ordinary exact solves of expected total size at
most n/2^t + 2tq/m, where t = ceil(log₂ m), by the
[nested sample solver](SHORT_RELEASE.md#paying-the-full-bill).
For the third item one can sort the d distinct nominees and locate
each member of C by binary search, costing O((d+|C|) log₂(2+d)).
Both costs matter. Taking m large reduces training volume but
increases the pair budget. The fraction guaranteed by group
colouring depends on that budget, so there is no automatic net
saving from taking m large.

In fact demanding the entire nominee order can cost Ω(q log q).
Double each of q coordinate rows by a cheaper parallel outsider,
with arbitrary order among the outsiders. Each unsampled row
nominates its own outsider. Conditional on R, under a uniform
outsider permutation those distinct nominees are uniformly ordered.
Their expected sorting cost is Ω(q log q) since a linear number
remain with constant probability. Even all the labelled training
and nomination sets together are independent of the permutation.
The problem itself is trivial on this example. It warns against
trying to make the full intermediate order a required output.
A useful next target is to hit only the links that can actually
witness an unreported winner, under partial information about K
and eligibility.

[Lean](../../LinearMatroid/AnchorLinks.lean) proves simultaneous row
removal from the prefix rank equality given the individual rank
tests, transfer to supersets and reconstruction of the link test.
The tail, colouring and cost arguments are written proofs.
[Tests](../../scripts/check_link_peel.py) enumerate every pilot on
90 small inputs over three fields and check both rank reconstruction
and coverage for every minimal witness disjoint from that pilot.
