# Rare agreement on independently swappable lists

[Many exchangeable lists](CUBE_SEARCH.md) give an exact solver with one information bound for all adaptively chosen minors.

Imagine two disjoint lists of labels A and B, matched one to one.
There is a fixed set C such that **every choice of one label from
each pair**, together with C, is a basis. I will call this a cube
of bases. Extra bases on these labels are allowed. In particular
this does not require a direct sum of parallel pairs as a minor.

If the general linear comparison conjecture fails, the hardest priors
must hide many such cubes. The two lists in each cube carry almost
the same long sequence of search answers. There is a subtlety.
Choosing the lists after seeing the order can itself create dependence.
The test below uses the probabilities for **fixed** label sets, before
choosing anything. It also works after a cheap public preparation.

## Statement

Use the [record priors](../rivals/HARD_SPLITS.md) of diverging rate R,
n labels, with strict cheap-first order Π. Let P be any public
preparation costing o(nR) expected comparisons, including its random
tape. For disjoint masks A,B write U,V for their induced orders.
Evaluate at the observed orders the number

    i(A,B) = log₂ [ Pr(U,V | P) / (Pr(U | P) Pr(V | P)) ].

In each probability hold the two masks fixed as parameters. Never
condition on the event that the masks are chosen. This is pointwise
mutual information and can have either sign.

Take integers m tending to infinity with m=o(R), and a tending to
infinity with L(a)=o(R), where L is the general comparison bound per
label in [group replay](GROUP_REPLAY.md). For example take m=floor(√R)
and a tower of twos of height floor(√R). Let 2 ≤ k=o(a).

With probability tending to one there are **k disjoint lists** each
of length at most n/(a+1), matched by position, such that for **every**
pair of lists

* the matching gives a cube of bases, with C allowed to depend on
  the pair,
* i(A,B) ≥ (1−o(1))mn.

In fact all choices of distinct representatives in the last k
positions of each large group work simultaneously. The order used
to match groups is public given the partition. U,V are the orders
of the label sets by weight, without matching information.

There is a version at the full comparison scale. For each fixed
failure probability δ>0 and all sufficiently large records, the same
conclusion holds with probability at least 1−δ and lower bound
c(δ)nR for some c(δ)>0. Thus the expected positive part of the
largest i over such cubes is Ω(nR). This need not give a single
fixed pair with high *average* mutual information.

## 1. Find the cubes

Run the [posterior gap experiment](GROUP_REPLAY.md#one-visit-of-size-s)
after P with m bits of surprise per noninsertion. Write T for the
n report indices and q for the number of insertions. Pointwise,

    Pr(T | P) ≤ 2^(−m(n−q)).

Take the [expiry groups](../prices/EXPIRY.md) at the true minimum
basis G. Call groups of size >a large. Write M for the number of
labels in the other groups. The [small group estimate](TOWER_REPLAY.md#paying-for-small-groups)
gives E(q+M)=o(n), using accuracy 1/√R. Indeed the cost divided by
R is o(n), including the extra probes used only for the bound.

In increasing date order, contract all earlier groups and restrict
to the current group. The fundamental graph of this slice is the
induced graph at G. To see this, every date prefix is spanned by
its own winners, since all fundamental neighbours of each outsider
there lie in the prefix. So contracting earlier groups amounts to
contracting their winners and deleting their outsiders. The slice
basis extends by the other winners, with single swaps lifting and
descending. Each group is connected by construction.

In a large group choose any two different representatives x,y.
Connectedness puts them on a common circuit. Extend that circuit
minus y to a local basis. Replacing x by y also gives a local basis.
Fix the rest of that basis. Do this in every large group and fix
whole bases in the other groups. Arbitrary local bases concatenate
to a basis by the contraction rule. This proves the cube claim,
even when neither representative was in G. Both lists are therefore
independent and coindependent.

**The matching can be recovered from A, B and C.** Take C ∪ A
as the reference basis and draw its fundamental edges from A to B.
In slice order this matrix is upper triangular with ones on the
diagonal. Indeed the chosen prefix basis spans its entire prefix,
so no later basis element can enter the fundamental circuit of an
earlier outsider. In any perfect matching, every column index is
at least its matched row index. The sums agree, forcing equality
everywhere. Hence a search for any perfect matching recovers the
original pairing without the groups or their order. Off-diagonal
edges may still be present.

## 2. One representative per group

Use a list A taking one label y per large group. Let h(A) count
the labels strictly later than their representative in their own
large group. The order U of A and

    O(n) + (m+5)(M + h(A) + q) bits

suffice to specify T given P. Use [group replay](GROUP_REPLAY.md)
to send G and forest degrees, the insertion mask and tree shape,
the merge of U with the final chain, and a mask for literal reports.
For every earlier or equal group member x, its bracket contains
the final slot of y because

    l(x) ≤ p(x) ≤ p(y) ≤ date(x) ≤ u(x).

Project this slot onto the current pivots to recover the report.
Send insertions literally to avoid any convention about ties. The
decoder can reject invalid tapes. It needs no matching as input.

In particular, a uniformly chosen member per large group has
conditional mean h(A) = Σ_large (size−1)/2. Even this one view,
including its mask, carries at least (1/2−o(1))mn bits about T
given P, by conditional coding and H(T|P) ≥ m(n−E q).
For the last k positions we have h(A) ≤ kn/(a+1) simultaneously.
This gives the stronger two-list result below.

## 3. Remove selection bias

Here is a finite bound. Condition on P. Fix a threshold s such that
on the runs of interest every T has probability ≤ 2^(−s). Each
view u determines a list of at most 2^b possible transcripts by
trying all tapes up to the budget, allowing one bit for rounding
and variable lengths. For each t let f(t) and g(t) be the probabilities
that the two respective lists contain t under their separate marginal
laws. Both sums are at most 2^b.

Fix λ>0. Call t popular if f(t)>2^(b−s+λ). There are at most
2^(s−λ) popular transcripts, so the probability of a popular actual
transcript of the required surprise is at most 2^(−λ).
Under the **product** law the probability that the two lists share
any nonpopular transcript is at most

    Σ_nonpopular f(t)g(t) ≤ 2^(2b−s+λ).

Under the true joint law, on pairs with i(A,B)<s−2b−2λ this
event therefore has probability at most 2^(−λ). Consequently
except with probability 2^(1−λ), whenever both views replay the
actual sufficiently surprising transcript within budget,

    i(A,B) ≥ s−2b−2λ.

Take λ=4n. There are at most 3^n ordered disjoint mask pairs.
A union bound works even if the groups, masks, and matching are
chosen from the completed run. The matching never enters either
probability. The bound is uniform in P.

Choose a deterministic ε=o(1) slowly enough that q+M ≤ εn with
probability tending to one. Use s=m(1−ε)n and
b=O(n)+(m+5)(εn+kn/(a+1)), rounded up. This proves the claim.
For the full scale version fix ε=1/16 and m=floor(cR). The same
small group estimate gives E(q+M)/n ≤ 9c+o(1). Take c small enough
in terms of δ and apply Markov's inequality. The resulting lower
bound exceeds mn/2 on the good event for sufficiently large records.

## What remains

This test concerns orders on sparse exchangeable sets. It is possible
to manufacture high agreement on a known cube just by correlating
the orders of two lists. That cube itself would be easy to optimise.
The question is whether we can expose enough *useful* comparisons
without knowing which cube works. The proof only builds the cubes
in hindsight. It does not give a universal linear algorithm.

[Lean](../../LinearMatroid/ExchangeViews.lean) checks the weighted
list count, popular mass estimate, triangular matching uniqueness
and product rectangle sum with
integer masses (clear denominators for rational laws).
[GroupReplay](../../LinearMatroid/GroupReplay.lean) checks the proxy
inequality. The matroid construction, coding and probabilistic
application above are written proofs.
