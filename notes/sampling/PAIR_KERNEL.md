# A symmetric rank table with an arbitrary residual matroid

[A rank bound on late rejections](RANK_TAIL.md) makes the paired
reduction robust. Additive rank error e leaves at most 2h+84e
undecided labels after six small-error repairs.

Partition 8h labels into m = 4h pairs, h ≥ 1. Suppose the rank of
the union of **any** j pairs is

    f(j) = min(2j, j+h, m).                                   (1)

No interchangeability of the individual elements is assumed. Use
a strict cheaper-first order with public tie breaking.

**Reduction in both directions.** In deterministic O(m) comparisons,
two selections certify exactly 3h winners and 3h losers, leaving
one rank-h minor on 2h labels. Conversely **every** rank-h matroid
on 2h labels occurs as precisely this residual problem, with any
prescribed internal order. The extension can have two complementary
bases and girth and cogirth 2h+2.

Thus even the full table of ranks on pair unions can hide the general
comparison problem. Arbitrary inputs can first be balanced by padding
with loops or coloops, at most doubling the size. As in the
[one-cap example](../structure/ONE_CAP.md), the lower direction is a reduction,
not a superlinear lower bound.

The example also limits the [correlated filter LP](FILTER_COUPLING.md).
On the extensions constructed here, in either polarity, the basic
rank bill cannot guarantee more than b net progress with rank-b
additions. Even the ordinary lifted pairs with table (1) resist a
much broader class of tests with the paid set chosen before
comparisons. Selection of the paid set is what changes the result.

## 1. Two selections, including the asymmetric case

Fix a target pair P. Contract any h other whole pairs. By (1) the
two labels in P together have rank one. The identity of the nonloops
is **independent of the h pairs chosen**.

Indeed change one of the h pairs and compare both contexts with
their union. P still contributes one over that union since
f(h+2)−f(h+1) = 1. Its loops stay loops and each nonloop already
spans P in the smaller contraction. If it became a loop, P would
contribute zero. Exchanges connect all choices.

In each pair designate a candidate for rejection.

* If one label becomes a loop in this test, call it weak and choose
  it, independently of the order. Call its mate strong.
* Otherwise choose the more expensive label.

Find the h cheapest candidates by linear selection. Every other
candidate loses globally.

To see this, start with the h selected pairs in full. They span
each weak candidate outside, and with the cheaper mate added they
span each ordinary candidate outside. We may **erase the strong
mates** from the selected weak pairs in these tests. Indeed, for
such a mate s, the other h−1 full pairs plus the target pair form a
context of h pairs. Even after adding its own weak mate, s raises
rank there. It thus raises rank over any smaller set without s,
including the remaining witnesses together with the target.
Removing s preserves the spanning test by subtracting one from
both ranks. Repeat for all strong mates.

All witnesses left are cheaper than the target. The two members of
an ordinary selected pair are at most its candidate in price, and
only the candidate is used for a selected weak pair. This certifies
the m−h rejections. Each certificate fits inside the same independent
set of at most 2h witnesses plus a single target pair. Even if this
set were charged at full size it would leave at least h net progress.

The dual has the identical table since 2j−m+f(m−j) = f(j).
Repeat in reverse order there to certify m−h winners. Contract the
winners and delete the losers. This proves the upper direction.
The weak case occurs, for example, in the direct sum of a uniform
rank-h matroid on the first members and a uniform rank-3h matroid
on the second members.

## 2. A way to combine two ranks

Let U,V be matroids on the same labels with ranks u,v satisfying
u(X)+v(X) ≥ |X| for every X. For 0 ≤ h ≤ m the following is a
matroid rank, with t = |X|.

    R(X) = min(m, t, u(X)+h, v(X)+m−h).                       (2)

Unit increments and normalisation are immediate. For diminishing
returns suppose a fresh label fails to raise rank. If the cap m
has been reached it remains reached. Otherwise a blocking term,
say u+h, is tight and does not increase. Then t−u ≥ h and v ≥ h.
On all supersets the v term is at least m, the nullity t−u cannot
decrease, and the increment of u stays zero. The other case is
symmetric.

For optimisation on at least m labels one selection even determines
which term to ignore for the whole greedy scan. Find the first m
labels H. If v(H) ≥ h then on earlier prefixes V-nullity is at most
m−h and on later ones the v term is at least m. Otherwise u(H) > m−h
and the symmetric argument drops the u term. For the remaining
matroid take its greedy winners and add the cheapest allowed number
of its rejections, then keep the cheapest m in the pool. Prefix
counts give (2). This specialises the [two-rank algorithm](../boundaries/TWO_RANKS.md).

## 3. Put the whole original problem between the selections

Take any matroid N of rank h on 2h labels. Fix a basis B, write A
for its complement and add two disjoint sets C,D of 3h labels each.
Pair B with h different labels of C and A with h different labels
of D. Pair the remaining 2h members of C with those of D.

Use (2) with

    u(X) = number of pairs met by X,
    v(X) = r_N(X ∩ (A ∪ B)) + |X ∩ D|.

The first is a partition rank. The second adds loops C and coloops
D to N. Each complete pair supplies a distinct member of B or D,
so v is at least the number of complete pairs, exactly t−u.
On j whole pairs v ≥ j, proving (1).

Contract C and delete D. For any core subset Y, C meets 3h pairs,
so u(C ∪ Y)+h ≥ m. Hence

    R(C ∪ Y) = 3h + r_N(Y).

Put C first, then the core in its unknown order, then D. Every
within-pair comparison is known. There are no weak labels in either
orientation. Indeed a union of h pairs and one label from another
has rank 2h+1 by (2), since 3h ≥ 2h+1. The dual has the identical
construction with N dualised, A,B exchanged and C,D exchanged.
This follows from the complement rank formula using
u(E−X) = m−t+u(X).

The h earliest pair maxima are exactly B and the h latest pair
minima exactly A. Thus the algorithm of section 1 returns D as
losers and C as winners, **leaving exactly N**. No comparison on
the core is needed to reach this point. All sets of size at most
2h+1 are independent since u ≥ ⌈t/2⌉. Any h+1 whole pairs form a
circuit. Duality proves the cogirth assertion. Split the pairs into
two transversals with at least h members of D in each. This is
possible since no pair contains two members of D. Each transversal
is a basis by (2).

### Exactly how much more would suffice?

The general linear comparison conjecture is equivalent to improving
the 3/4 fraction of certified statuses here to **3/4 + ε** in
expectation, for any absolute ε > 0, in expected linear comparisons
on every order. A status may be either a winner or a loser and must
always be correct. The procedure may choose completely different
labels from the two selections. Even the constructed subclass suffices.

For an arbitrary instance M on h labels, use N = M ⊕ M* on two
copies. Use the original order on one and the reverse on the other,
placing the copies consecutively. Its rank is h. Each pair of copies
has complementary statuses. Embed this N with C first and D last
as above. Every comparison in the extension is free or costs one
original comparison. Of the expected (6+8ε)h statuses at most 6h
are padding. Projecting to the original labels loses at most a factor
two, leaving at least 4εh expected decisions. Contract the certified
winners, delete the certified losers and repeat on the residual
minor. The expected sum of original sizes is at most h/(4ε), so this
terminates almost surely with the claimed linear comparison bound.
The reverse implication follows by solving the whole extension.

This makes the threshold relevant even for algorithms which never
form a residual matroid themselves. On the embedding orders, all
within-pair outcomes and both selections of section 1 can be supplied
without learning anything about the original order.

## 4. What sampling cannot buy

For the basic [rank bill](FILTER_COUPLING.md#what-would-defeat-every-such-design)
at price one and 1 ≤ b ≤ 2h+1, give each label of a nonempty virtual
set of size t the same price

    y(t) = min(1, 1/2+h/t, 3h/t).

This is feasible by (2) and u ≥ t/2. Any allowed virtual set at
a paid set of size s has t ≤ s+b, by girth. Thus with n = 8h
the dual bill is at least

    s + n y(s+b) ≥ n−b.

For the middle and last terms use x+c/x ≥ 2√c with x=s+b,
c=nh or 3nh respectively. This limits the guarantee of the LP.
It applies even when its designers know the hidden core.

### Actual rejections on the ordinary lifted pairs

Take just the rank min(m,t,u+h), with no core term. Consider
any strategy choosing a single S before comparisons, then certifying
losers only when they lose on some restriction contained in S plus
at most b extra labels. Allow unlimited tests, even chosen knowing
the entire order. For b < h there is an order on which the expected
number certified minus |S| is at most 2+4b.

Generate a uniform permutation of the pairs, keeping each consecutive.
Fix S of size s. If s+b ≥ m then even reporting all m losers nets
at most b. Otherwise the total cap never binds. In any test only
second members can lose. For a given pair to lose a member there
must be at least h−b complete S-pairs earlier, since each addition
can complete at most one pair. Write d for the number of complete
S-pairs. If d < h−b no loss is possible. Otherwise each pair has
probability at most 1−(h−b)/(d+1) to have enough predecessors, by
uniform position among itself and the complete pairs. For a complete
pair itself the denominator is d. Since 2d ≤ s, the expected net is
at most

    m − 2m(h−b)/(s+2) − s
      ≤ m+2 − 2√(2m(h−b)) ≤ 2+4b,

using √(1−b/h) ≥ 1−b/h. Average over the strategy to get the
asserted order. Reversal preserves the distribution with independent
fair orientations, so the strategy can also choose its polarity
before comparisons. At b = 2 the adaptive selection in section 1
achieves at least h on every order in this same charging convention.
The bound does not restrict what can be deduced by other comparison
algorithms or what can be learned from a smaller subset for free.

## 5. Even random rank probes can miss the core

Against a reference oracle replying min(m,t,u+h), the hidden term
in (2) can change the answer only if

    |X ∩ C| > 2h,       |X ∩ D| < h.

Indeed the core nullity is at most h, and strict improvement requires
both t > v+3h and v < h. Randomise the layout keeping the public
pairs fixed. For each of the 2h filler pairs flip independently which
label is C and which D. Group the other 2h pairs into h couples of
pairs. In each couple fix one padding position per pair, tossing a
fair coin to assign the C,B and D,A roles to the two pairs. Assign
the prescribed basis and nonbasis labels to their roles.

For any fixed query X, the difference of the two padding counts is
a sum of 3h independent fair signs with coefficients in {−1,0,1}.
Its chance of exceeding h is at most exp(−h/6) by the exponential
moment bound cosh(t) ≤ exp(t²/2) at t=1/3. Until the first difference
an adaptive algorithm follows the reference oracle's answers.
A union bound on that path gives probability at most q exp(−h/6)
of detecting a difference in q rank queries, also for randomised
strategies. For a nonuniform core some query always distinguishes
the two oracles. Take C together with a dependent h-subset of the
core. The reference gives m and the hidden rank is smaller. A uniform
core gives the reference oracle everywhere, since v < h then forces
the core subset to be independent.

This last experiment supplies the pairs but no input weights revealing
the layout. Rank queries are free in our comparison problem. The probe
bound concerns inferring structure from the unweighted oracle alone.

## Checks

[Lean](../../LinearMatroid/PairKernel.lean) verifies the rank construction
under the cover and rank monotonicity hypotheses, the prefix branch
test, rank identities, necessary imbalance, and the two local
contraction arguments for the selections. The finite set construction,
assembly of the selections, LP and probabilistic lower bounds are
written proofs. [The checker](../../scripts/check_pair_kernel.py) tests all 40,320
orders of an asymmetric example and 1,920 orders of embedded instances.
