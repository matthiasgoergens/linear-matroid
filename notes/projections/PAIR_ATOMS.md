# Two releases remove sorting for hidden pivotal pairs

[Hidden blocks](BLOCK_ATOMS.md) generalise this to varying ranks, internal dependencies and order deletions.

Consider any matroid M on n ≥ 2 labels. In the actual strict cheap-first
order designate disjoint consecutive pairs whose swaps change greedy.
Let h labels be left over. Only the unweighted matroid is given.
Break ties publicly and count weight comparisons only.

Put H = 1 + log* n and F = H ⌈log₂(2H)⌉². For any integer k ≥ 2,
write L = log₂(2k).

**Theorem (written proof).** Exact Las Vegas optimisation takes expected

    O(n + F (n/k + h k⁵ L²))                                      (1)

comparisons on each input. In particular at k = F the cost is **linear**
for h ≤ n/(F⁶ log₂²(2F)). There is no promise on other orders or on
the behaviour of the algorithm's minors. No estimate of h is needed.
This improves the linear regime from the [sorted sample](../prediction/FLAG_SAMPLE.md)
for pairs. The [pruning algorithm](PAIR_PRUNING.md) still gives a
useful tradeoff at larger h.

The new step is to use two releases for different purposes. The first
provides groups instead of pruning the graph over many rounds. The
second provides a **reference basis** with few disjoint improving
exchanges across those groups. This lets us use local rank oracles
to recover the pairs without even sorting within groups.

## 1. The projection and its short description

Use the [colour release](COLOUR_PAIRS.md#what-a-single-release-sees)
on S. Reserve one copy per label outside S in the two-copy union,
greedily scan both copies of S in their true order, then finish
the remaining copies in public order. Write c for the entire count
vector and t for the number of designated pairs wholly in S. We use
these facts from that proof.

* The expected cost given S is O(n + F(h+t)) by [sparse count
  repair](../repair/PRICE_ROUNDS.md). The output is the sum of
  two basis masks. Take any such decomposition by unweighted search.
* The number of entries different from one is at most 3h+2t.
  Indeed the ideal vector there has at most h+2t exceptions and
  the actual vector differs by at most h units in each direction.
* Sets U with c(U) = 2r(U) are tight. Atoms are classes of labels
  inseparable by tight sets. At most one released label lies in each
  atom. At most 2h pairs with exactly one released endpoint lie in
  different atoms.
* If B is either basis of the decomposition, no exchange B−x+y
  with both ends released can have y cheaper than x. It would
  improve the middle scan keeping the very same exterior copies,
  by recolouring the copies according to the changed basis and
  the other basis.

Here and below the last assertion concerns feasible exchanges only.
The vector c is uniquely determined by S, the fixed order and the
public conventions. The solver's internal coins affect cost only.

Use the following counting argument twice. Assign every possible
vector v in {0,1,2}ⁿ a mass μ(v) independently per coordinate, with
probability k⁻¹² of a non-one, split equally between zero and two.
Let J(v) = 1 + ln(1/μ(v)). Thus for a release

    E J(c) = O(1 + n/k¹² + L(h + E t)).                            (2)

To absorb the additive one we first try the local all-ones decoding
of Section 5 on M itself. When its classes are all pairs, compare the
members and [verify the predicted basis](../../THEORY.md#verification-and-sampling)
in expected O(n) comparisons, returning on success. Skip verification
if the proposed set is not a basis. For h = 0 this succeeds by the
same tight-set proof as in Section 5. We may therefore assume h ≥ 1
throughout the remaining analysis.

Here is the uniform estimate we need. If for each fixed v a
nonnegative statistic D(v) satisfies

    Pr[c = v] ≤ exp(A − D(v)/b),

then E D(c) ≤ b(A + E J(c)). Indeed the probability that
D(c)/b > A + ln(1/μ(c)) + u is at most exp(−u) by summing over v.
Integrate over u ≥ 0. The argument works conditionally on any
history before drawing the release. In particular we can use a
witness chosen from v and the fixed actual order, however hard it
would be to find by comparisons.

## 2. A sparse graph and the first release

Run the mutual nomination construction from [colour pairs](COLOUR_PAIRS.md#short-lists-and-paths)
on twelve independent uniform k-colourings. Union their graphs on
the full ground set, ignoring retirement predictions. The resulting
graph G has maximum degree less than d = 12k. Its expected construction
cost is O(n + F(n/k + k h)). The expected number of missing designated
edges is O(k h + n/k¹²). In each run at most O(k h) bichromatic
true edges are lost. A fixed true pair is monochromatic in all
twelve runs with probability k⁻¹².

Condition on G. Mark labels independently with probability 1/(4d),
and release just those marked labels without a marked neighbour.
A fully released pair is a missing edge with both endpoints marked.
Consequently for this first vector c, writing W = h + n/k¹²,

    E t = O(W),                E J(c) = O(L W).                    (3)

We take h ≥ 1 as explained above. We will use the atoms of c as
groups, with a cutoff K = 2d.

### Few true pairs split between atoms

For a fixed possible vector v let b be the number of designated
pairs in distinct v-atoms. From them choose at least Ω(b/d²) pairs
whose unions of closed G-neighbourhoods are mutually disjoint.
Indeed each pair conflicts with O(d²) other pairs by distance at
most two and disjointness of the designated matching. Choose the
subfamily deterministically given v,G and the true pairs.

On each chosen pair require its first endpoint marked and the other
endpoint and all neighbours of the first unmarked. These independent
events have probability Ω(1/d) each and force exactly one endpoint
released. For c = v at most 2h events can occur. If X counts them,
E[exp(−X)] ≤ exp(−Ω(b/d³)) by independence. Hence

    Pr[c = v | G] ≤ exp(2h − Ω(b/d³)).

Use the uniform estimate and (3). The expected number of true pairs
split between atoms is O(k³ L W).

### Few labels in large atoms

Let a labels be in v-atoms of size greater than K. Within each such
atom match vertices along nonedges of G until the remaining vertices
form a clique. At most d remain per atom, giving Ω(a) disjoint
nonedges. Thin as above to Ω(a/d²) with disjoint neighbourhoods.
Each has probability Ω(1/d²) of both endpoints being released by
marking both and avoiding all their neighbours. These events are
independent. None can occur if c = v. Hence

    Pr[c = v | G] ≤ exp(−Ω(a/d⁴)).

Thus O(k⁴ L W) labels in expectation are in large atoms. Keep the
atoms of size at most K as small groups. Set the other labels aside
but retain them in the matroid.

## 3. A second release controls cross-group exchanges

Conditional on everything so far, independently in each small group
X release one uniformly chosen label with probability |X|/K and
none otherwise. Release no label set aside. Each eligible label
is released with probability 1/K. Only pairs split between atoms
can have both endpoints released, at probability at most 1/K².
For the new counts c' we obtain

    E t' = O(k L W),            E J(c') = O(k L² W).                (4)

For any possible vector v choose the first basis B(v) of a fixed
public decomposition, ignoring impossible vectors. On the small
groups consider improving fundamental exchanges at B(v) between
distinct groups. Take a maximum matching of size m on the labels.
A greedy thinning leaves at least m/(2K) edges disjoint even in
their **groups**, since at most K matching edges touch one group.
Each has probability 1/K² of both labels being released, independently
after thinning. This contradicts the last projection property if c' = v.
Thus the conditional probability is at most exp(−m/(2K³)).
The uniform estimate now gives

    E m(c') = O(k⁴ L² W).                                         (5)

Only B = B(c') needs to be computed. For analysis take Z consisting
of the labels set aside and both ends of a maximum matching in (5).
It meets every improving fundamental exchange crossing groups, treating
each set-aside label as a singleton group. We have E |Z| = O(k⁴ L² W).
There is no need to learn the exchanges or Z.

## 4. What the reference basis lets us compute

On each group X use the local matroid

    M_X = (M / (B − X)) restricted to X.

Let N be their direct sum. The following comparison is about greedy
answers, written G_M and G_N. Neither has to be computed here.

**Localisation lemma.** In any order for which Z covers all improving
cross-group exchanges at B,

    |G_M △ G_N| ≤ 4 |Z|.                                          (6)

In both matroids force the B decisions on Z by contracting Z ∩ B
and deleting Z − B, and restore the forced bits afterwards. Each
answer changes by at most 2|Z| bits by moving forced winners to
the front and forced losers to the back and using [inversion
matching](../exchanges/INVERSION_MATCH.md).

The forced answers coincide. In the reduced matroid the reference
basis is B − Z. Its exchanges are the original exchanges induced on
the remaining labels, by the definition of contraction. Taking local
minors there gives the same local problems as forcing in N, by
commuting contractions and deletions on disjoint sets.

It remains to see why no improving cross exchange implies exact
localisation. Every local winner x in X gains rank over all reference
members outside X together with the cheaper labels of X. Each cheaper
external label y is spanned by that set. Indeed its fundamental support
in the reference basis contains only external members or members of
X cheaper than y, since otherwise there is an improving cross exchange.
Use the singleton support for a basis member. Thus x also gains rank
over its actual predecessors. Local ranks sum to the original rank
since the reference members in each group form its local basis.
This proves equality. See [ImprovingCuts.lift](../../LinearMatroid/ImprovingCuts.lean).

## 5. Decode without sorting

Use (6) on the actual order and on the order reversing every designated
pair lying within one group. No cross-group comparison changes, so
the same B,Z work. Greedy on M reverses exactly those pair decisions
since each swap leaves the prefix of every later block unchanged.
The second order is only a proof device. We do not rerun either release.

Call a small group good when it is tiled by internal true pairs and
both greedy answers there agree between M and N. The number of small
groups failing the test is at most

    h + 2 (number of split pairs) + 8|Z|.

On a good group the two local greedy bases are complementary. Therefore
every local subset U has |U| ≤ 2r_X(U). Equality holds on prefixes of
whole pairs, since both orders have the same set at each such prefix
and both bases saturate it. These tight sets are closed under unions
and intersections. They separate distinct pairs. None can separate
the two endpoints of a pair. Intersect a separating set with the prefix
through that pair and unite with the preceding prefix. This would give
an odd tight set.

Thus the atoms of the **local all-ones vector** are exactly the pairs.
Compute these classes by free rank queries and compare the two members
of each size-two class, predicting the cheaper one. Use arbitrary bits
elsewhere, including on labels set aside. This requires at most n/2
comparisons. The expected number of errors is

    O(k · k⁴ L² W) = O(h k⁵ L² + n/k).

Apply sparse count repair with individual labels to finish exactly.
The two releases cost O(n + F(h + E t + E t')) each or less, absorbed
by (1), as is graph construction. This proves the theorem.

[Lean](../../LinearMatroid/PairAtoms.lean) checks tight union and the
inseparability of a pair from the rank axioms and the indicated
cardinality and feasibility hypotheses. The probabilistic argument,
algorithm and its total cost are written proofs.

## Limit

The h term still uses consecutive pivotal pairs in the true order.
For example in a uniform matroid only the rank boundary can be pivotal.
This result gives no universal near-perfect pairing. Its more general
ingredient is (6), which can transfer other local solvers if a cheap
reference with few disjoint improving cross exchanges is available.
