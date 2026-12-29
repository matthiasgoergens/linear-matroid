# One unit of prediction advantage per released label

[Sample-only predictions](SAMPLE_SCORE.md) tolerate approximate counts even if the solver succeeds only occasionally.

[Recovering the split votes](FACE_VOTES.md) improves the guaranteed
score to s plus the number of sampled splits, with a definite vote
on every label. An optimisation over closed sets works for any rank.

The [price test](RESERVATION_PATHS.md) looks at two bases, one of
which is the unknown answer. Here we can choose a sample **without
knowing any optimal decisions**. Mistakes are allowed on both sides
of the sample. Count a correct vote as +1, a wrong one as −1 and
an abstention as zero.

**Theorem.** Suppose n labels partition into two bases. Release any
set S of s labels. One solve on two copies of S and expected O(n)
additional comparisons give total score **at least s on every run**.
Equivalently, filling abstentions by fair coins gives at most
(n−s)/2 expected membership errors. S can depend on earlier comparisons.

The projection can be harder than an ordinary restriction. In particular
we do not get to charge just O(s) comparisons for that solve. Below
we give rank tests for samples solvable by selection or shy heaps.

## Algorithm

Use strict cheap-first order and the [two-copy union](HALF_ELIMINATION.md#one-solve-on-the-exterior).
Each basis colours into two original bases. In terms of the counts c
per label the basis conditions are

    0 ≤ c ≤ 2,    c(E) = n,    c(X) ≤ 2r(X) for every X.

Sufficiency follows from matroid union on the parallel extension.
One copy of every label is feasible by the two-base hypothesis.
The unrestricted optimum has counts 2G where G is the original
greedy indicator, by applying the rank formula to label prefixes.

Freeze one copy per label outside S, contracting it and deleting its
twin. Solve on the 2s remaining occurrences. Lift to a basis with
counts c. On each label choose its first c copies, using public ties.

Draw the following graph implicitly. A cheaper recipient j gets
an arrow i → j if transferring one unit of c from i to j is feasible.
Feasibility is free. All weight comparisons in this rule use the
original labels.

* On S vote winner at count two, loser at zero and abstain at one.
* Outside S vote winner if an arrow arrives from S, loser if an
  arrow goes to S. Otherwise abstain.

Only two batches of [shared extrema](../../THEORY.md#verification-and-sampling)
are needed. For each frozen label find its dearest possible sampled
donor and cheapest possible sampled recipient and compare with itself.
Ignore an empty neighbourhood. There is no need to list the arrows.

Equivalently each vote uses the count the label gets when released
alone in addition to S. The old optimum remains feasible. An improving
swap in the enlarged problem must involve the new label. If any exists
the count must change, since keeping it fixed leaves the old optimum
best. The direction is forced. For example, if no improving arrow
enters the new label, keep its first copy contracted and allow the
second. There is no improving swap, so increasing its count cannot
help. Dually for a decrease. The two directions never conflict.

## Why votes cannot conflict

For distinct i,j the transfer is feasible exactly when **every tight
set containing j contains i**, where tight means c(X) = 2r(X).
This follows by substituting into the integer inequalities, including
the effective bounds on individual counts (the set E−i detects an
empty donor, and {j} detects a full recipient).

Consequently the arrows are transitive. None joins two sampled labels
by optimality. A frozen label cannot both receive from and send to
the sample. Let P and N be the positive and negative frozen votes.

For any subset D of S, the set D ∪ P is closed under outgoing arrows.
Indeed arrows from D end in P, and a step from P continues a path
from S. Reversing directions gives the corresponding statement for
D ∪ N and incoming arrows.

## The count that pays for a mistake

If A is closed under outgoing arrows, then

    2|G ∩ A| ≥ c(A).

Fix the current basis outside A and optimise inside. Every local winner
is a global winner by [one-sided lifting](../exchanges/IMPROVING_CUTS.md#one-direction-is-enough-to-certify-a-block),
since no cheaper outside occurrence can replace an inside basis member.
The local rank is c(A). For incoming closure reverse the inequality
by taking complements.

Let u,v count wrong full and wrong empty votes on S. Let l,w count
sampled splits that really lose and win, respectively. With p,m the
numbers of errors on P,N, respectively, we get

    2u + l + p ≤ |P| − p,         2v + w + m ≤ |N| − m.

For the first inequality take D to consist of the wrong full labels
and the losing splits. Every member loses, so the gain must come
from P. Each correct frozen vote contributes one unit. For the other
inequality use the wrong empty labels and winning splits with N.
These choices are only for the proof.

Adding gives twice the number of errors plus the number of sampled
splits at most |P|+|N|. Subtract from the number of votes to get s.
The same proof works if all neutral frozen labels vote the same
way. For example the complement of N among frozen labels is closed
towards cheaper recipients and has no arrow to S. The original
abstaining rule is sharp on disjoint pairs when S is a union of pairs.

For an independent release rate q, let A be the expected number
of nonabstentions. A label's vote ignores its own coin. Thus the
expected number of nonsplit sampled labels is qA and is at least
q²n. The expected error count among all votes is at most (A−qn)/2.
In particular sparse activation near A = qn gives almost pure votes.
The score bound itself requires no independence.

## Enlarging a solved sample

Among the neutral frozen labels choose any set T with no arrows between
its members. The old solution already solves S ∪ T. All newly available
exchanges fail to improve, so optimality follows from the exchange
criterion. Recompute the votes for a guaranteed score of s + |T|.

One can get within εn of the largest possible such extension in
expectation with O_ε(n) comparisons. Take a left and right copy of
each neutral label and put i → j across the copies. A maximum matching
of size h gives a path cover with m−h paths on m neutral vertices.
Transitivity means that each path contributes at most one vertex to T.
Conversely discarding the labels of a minimum bipartite vertex cover
leaves at least m−h labels. Use the
[near-minimum cover algorithm](../certificates/PIVOT_DESCENT.md) instead.
There is only one possible strict price direction per ordered proposal.
If the same two labels occur in opposite directions, the left and
right copies can be treated as separate keys with deterministic tie
breaking. Repeating the extension alone cannot evade a large chain.

## Finding a sample from ranks

Write σ(X) = 2r(X) − |X|. The rank of all copies of A ⊆ S in the
projected problem is

    g(A) = |A| + min { σ(X) : X ∩ S = A }.

Indeed the [copy rank formula](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
minimises 2r(X) plus the number of available copies outside X, then
subtracts the number of frozen copies. One may include all of A at
no increase and omit S−A. Greedy uses only these grouped ranks to
determine its counts.

Choose a chain of sets C from ∅ to E with σ(C) = 0. Test the following
condition for S by unweighted search.

    σ(X) ≥ min over C in the chain of |(X △ C) ∩ S|    for every X.

It implies equality in the projected minimum with the distance to
the closest chain trace, since changing one label changes σ by one
in absolute value. Starting at the closest C, toggle the disagreeing
sample labels. Equivalently

    g(A) = min over C of (|C ∩ S| + 2|A − C|).

This is precisely the rank on paired occurrences for nested upper
quotas |C ∩ S| on all copies of each trace C ∩ S. Process the successive
differences by inserting two copies per new sample label and deleting
one per new label in the batch. This [shy heap](../heaps/HEAPS.md)
minimises survivor weight by deleting maxima. It uses O(s) comparisons.
With just ∅ and E the test becomes σ(X) ≥ min(|X ∩ S|, |S−X|),
and selecting the cheapest s of 2s copies suffices. Independent
direct summands may choose separate samples and chains.

**Quantitative target.** On every two-base input it would suffice
to find and solve a sample with expected size at least 0.653n in
expected O(n) comparisons, including any extensions. The error fraction
is at most 0.1735. [Shared padding](../structure/SHARED_PADDING.md)
with e.g. 2,000 repetitions transfers this to arbitrary matroids
with error at most 0.1735·1.002 < 0.174. Apply
[ticket replay](../repair/TICKET_REPLAY.md). Even an arbitrary fixed
positive fraction would give a [weak predictor](../sampling/TILT_PAIR.md).
The rank test is only one sufficient way to solve a sample. We have
no such general guarantee.

**A different target for sparse votes.** There is no need to fill
abstentions when very few labels react outside the sample. If a is
the number of votes, the score charging 64/5 per mistake is at least

    a − (64/5)(a−s)/2 = (32s − 27a)/5.

So it suffices on all two-base inputs to choose and solve samples
in expected O(n) comparisons with E[32s−27a] ≥ δn for any fixed
δ > 0, by the [partial score transfer](../structure/SHARED_PADDING.md).
This allows arbitrarily small constant sampling fractions if the
expected number of extra votes is less than 5/27 of the sample size
by a fixed margin. For a concrete class, take disjoint parallel pairs
and release both members of an arbitrary constant fraction of the
pairs. No other label reacts and all votes are correct. Merely choosing
an independent random sample need not have this property.

## Verification

[Lean](../../LinearMatroid/HalfVotes.lean) proves transitivity in the
tight-set formulation, exclusion of conflicting votes, closure, the
rank lifting inequality on occurrences under the fundamental support
hypotheses and the margin arithmetic. The copy and sampling reductions
and the algorithmic bounds are written arguments.

[The finite check](../../scripts/check_half_votes.py) enumerates all
405 labelled rank-three binary matroids on six labels admitting two
disjoint bases, all 64 release sets, and both ways of completing neutral
frozen votes. It checks the single-release interpretation and the score.
Of 51,840 tests, 38,904 attain equality with a nonempty proper sample.
