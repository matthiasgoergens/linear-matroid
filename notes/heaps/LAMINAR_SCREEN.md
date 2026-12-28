# Using a laminar relaxation on an arbitrary matroid

**Update.** [Merging along the tight tree](LAMINAR_MERGE.md) improves
root repair to deterministic O(n log₂(2+k)) comparisons.

[Rank-calibrated cubes](../interleavings/RANK_CUBE.md) bound the number
of errors by (height + 1) times the relaxed nullity and exhibit
an obstruction to estimating it by random completions.

Take any matroid M and a laminar family of subsets of its labels,
including the whole ground set. Give every node A the upper quota
r(A), its actual rank in M. Minimise in strict weight order. The
[laminar solver](DIRECT.md) gives the relaxed basis H in linear
comparisons. Every independent set of M respects the quotas, and
the root quota gives the same total rank.

What can we learn from **just H**, forgetting even the comparisons
used to find it? For a chain of quotas there is an exact answer to
the following question for every target set T, including sets chosen
after seeing H.

> How many labels of T could simultaneously belong to the real optimum?

One unweighted rank calculation per layer suffices. The same answer
can be computed on a branch of a general tree when the targeted
rejections occur on that branch. There is also an exact repair
algorithm when H has small nullity, even if the number of mistakes
in H is linear.

## The comparisons implicit in the answer

Call A tight if |H ∩ A| = r(A). Assign each rejected label x to its
smallest tight node A(x). Write C(x) = H ∩ A(x). Then

    every member of C(x) is cheaper than x.

Indeed at rejection some containing node was full. It stays full,
and the smallest final tight node is contained in it. Conversely,
**any** order satisfying these precedences has relaxed answer H.
Induct through that order. A member of H fits because H is feasible.
A label outside H is blocked by its assigned quota. This also covers
zero quotas and loops.

For the group X assigned to a single node with C = H ∩ A, at most

    r(C ∪ X) − r(C)

members of X can be real winners. A winner still raises rank after
retaining just C and its cheaper group mates. We may even solve
the restriction to X after contracting C and certify every local
loser globally. No weight order inside C is needed.

## A sharp simultaneous bound

Take any target set T such that the prerequisite sets of T − H form
a chain. In particular T is completely unrestricted for nested quotas.
Construct the following order.

1. Put T ∩ H first.
2. Visit the distinct prerequisite sets in increasing order of inclusion.
   Put the as yet unseen members of the current prerequisite set first,
   followed by all its targeted rejections.
3. Put the remaining members of H, then all remaining rejections.

Break every internal tie arbitrarily. The order satisfies all required
precedences. **Greedy in M in this order maximises the number of T
winners over every order giving H.** Thus this calculation has no
hidden assumption on the actual order. Applying it to the complement
also gives a lower bound, exact when the complement qualifies.

Here is the rank formula. Regard T ∩ H as a first group with empty
prerequisites. Write Jᵢ for the successive target groups, Cᵢ for their
nested prerequisites, and Tᵢ for the union of groups through i. Start
with T₀ empty and number the groups from one. The maximum is

    b(T) = ∑ᵢ [r(Cᵢ ∪ Tᵢ) − r(Cᵢ ∪ Tᵢ₋₁)].

To prove the upper bound, take an arbitrary consistent order with
real optimum G and put Yᵢ = G ∩ Tᵢ. We first show

    r(Cᵢ ∪ Yᵢ) − r(Cᵢ ∪ Yᵢ₋₁) = |G ∩ Jᵢ|.

Scan Yᵢ in actual weight order after contracting Cᵢ. Every new group
winner still wins because all prerequisites are cheaper. Before all
prerequisites have appeared in the actual order, no new group member
can have appeared. So each old winner counted by the scan of Yᵢ₋₁
alone still counts then. Afterwards every actual winner passes the
contracted test. This proves the equality by unit rank increments.

The gap r(C ∪ Tᵢ₋₁) − r(C ∪ Yᵢ₋₁) can only decrease when C grows,
by diminishing returns. Induction therefore gives

    |Yᵢ| + r(Cᵢ ∪ Tᵢ) − r(Cᵢ ∪ Yᵢ) ≤ sum of the first i terms of b(T).

Drop the nonnegative gap. The constructed order attains equality
in the final count because just before group i the labels already
present are exactly Cᵢ ∪ Tᵢ₋₁.

For an example where separate bounds overcount, let the first node
contain two parallel copies of e₁ and a copy of e₂. Add e₃ and a
second copy of e₂ at the root. The quotas are two and three. Let H
take both e₁ copies and e₃. The two rejected copies of e₂ each have
individual bound one, but their joint bound is one.

## Testing for concentration in random projections

The attaining order depends only on T and the precedences. It works
**simultaneously in every matroid on the labels**, even if the rank
function being evaluated differs from the one used to set quotas.

For example choose a reference basis B of M of rank q. Release each
of its rows independently with probability p and write D for the
unreleased rows. The [projection algorithm](../projections/RELEASE_OVERLAP.md)
contracts D. Treat its labels as loops in the projection, so its rank
function on the original ground set is

    r_D(A) = r(D ∪ A) − r(D).

For a chain and any target set T, compute b_D(T) by the formula
above with r_D. Then

    max over orders giving H of E_D |F_D ∩ T| = E_D b_D(T),

where F_D consists of projected winners. The maximising order is
chosen **before** seeing D. The expectation can be enumerated for
free. More generally the same calculation maximises any nonnegative
weighted sum of target counts across a fixed family of matroids.

Take p = 2^(−t) for a fixed positive integer t, L = t+1. On a
two-basis input, search for a basis B such that

    max over |T| ≤ 64Lpq of E_D b_D(T) ≤ pq/3.

This is an exact test for the worst possible concentration on a pool
of that size given only H. If it passes, the frequent labels of the
actual order have total projected mass at most pq/3, since there are
fewer than 64Lpq of them. Thus a single release batch has at least
4Lpq expected nominations for at most 2Lpq expected recursive size.
A failure gives an explicit consistent order witnessing concentration
for that B. It need not be the true order. Tests for different bases
can have different witnesses. As usual one may choose B after solving
the relaxation, then draw fresh release coins.

For a concrete success even without any order information, take q
parallel pairs and t = 14. A target contains at most |T| possible
winning pairs, each released with probability p. Thus the maximum is
at most 64Lp²q < pq/3. At the other extreme the uniform example in
the overlap argument is handled directly by the next test.

## Local repair when the count is inconclusive

For a tight A, H ∩ A is the greedy answer of the laminar problem
restricted to A with just A and its descendants. Indeed all its
rejections have a tight witness within A, by minimality of A(x).
Consequently at every cheap prefix P inside A,

    |H ∩ P| ≥ r(P).

Let k(A) = r(A) − r(H ∩ A). Take a maximal independent subset of
H ∩ A and extend to any basis B of M restricted to A, without weight
comparisons. We omitted just k(A) members of H ∩ A. Thus

    0 ≤ r(P) − |B ∩ P| ≤ k(A).

[Simultaneous prefix repair](../repair/PREFIX_REPAIR.md) solves the true local
problem in expected O((1+k(A)) |A|) comparisons. At the root this
is an exact algorithm for M. At any other node all its local losers
remain losers globally. For several disjoint tight nodes the costs
and the numbers |A| − r(A) of certified losers add.

The root argument works for **any** cheaply optimisable relaxation
of the same rank whose independent sets include those of M.
Nullity is an observable bound on prefix deficit. It can be much
smaller than membership error.

For example use r pairs (bᵢ,xᵢ) ordered as written with quota i on
the first i pairs. Take b₁=e₁, bᵢ=eᵢ₋₁ for i>1, and xᵢ=eᵢ.
The quotas really are the prefix ranks. H takes all b's, of nullity
one for r ≥ 2. Real greedy takes b₁ and all xᵢ for i ≥ 2. The sharp
count permits r−1 misses, yet one round removes every positive
prefix deficit of the extended basis.

## A target for the general problem

On two supplied bases of size q, choose a hierarchy in expected O(q)
comparisons, solve the relaxation and use the ranks above. Either of
these guarantees on every input would suffice for exact expected
linear comparisons on arbitrary matroids, with fixed positive δ
and fixed K.

* Disjoint tight nodes with k(A) ≤ K and expected total nullity
  ∑ (|A| − r(A)) ≥ δq. Use the sound loser version of the
  [partial step](../projections/PARTIAL_STEP.md) by duality.
* Disjoint target sets Tⱼ, each with nested prerequisites, with
  E ∑ (|Tⱼ| − 96 b(Tⱼ)) ≥ δq. Predict their union as losers by
  [noisy prediction](../certificates/NOISY.md) in the reversed dual. The maximising
  orders need not agree between targets.

The hierarchy need not be the same in the primal and dual. Both tests
can be evaluated from H and unweighted information, even by searching
all target packings. Finding a hierarchy with enough progress in
general is open. For a uniform matroid the root alone gives k = 0.
For disjoint components with bounded local defects the first test
can succeed even with linear root defect.

## Checks

[LaminarScreen.lean](../../LinearMatroid/LaminarScreen.lean) proves the
group increment from greedy tests, the nested rank bound by induction,
and the deficit arithmetic. The precedence characterisation, attaining
order and applications to the algorithms are written proofs.
[scripts/check_laminar_screen.py](../../scripts/check_laminar_screen.py) tests the rank
claims and local basis extensions on 3,000 binary instances and the
nullity-one family through rank 32. It compares the sharp bound to
all consistent orders on 100 six-label chains.
A further 50 chains check simultaneous attainment across every
contraction of a fixed basis for a random target.
