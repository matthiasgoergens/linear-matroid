# Five reference bases from sampling in every contraction

[Four references](FOUR_REFERENCES.md) now follow without a weak prediction hypothesis by changing records at each size ceiling.

Suppose expected linear comparisons fail for arbitrary matroids.
There is a sequence of hard priors with the following properties
on the **same** instances. Write G for the true minimum basis, p
for its membership marginals, f(S) = r(S) − p(S) and R for a
comparison rate tending to infinity.

* The local prediction, posterior movement and expansion inequalities
  of [local records](LOCAL_RECORD.md) hold with new absolute constants.
  They now allow paid exact subproblems as well.
* There is a fractional basis x with every coordinate in [1/5,4/5]
  and r(S) − x(S) ≤ C f(S) simultaneously for every set S, for
  one absolute constant C. The actual marginals need not be in
  that interval.
* Five fixed bases cover every label in both polarities. The
  expected maximum, over all true prefixes P, of their total
  deficit Σⱼ (r(P) − |Bⱼ ∩ P|) is o(n). The same holds for the
  maximum over all sets filled by every possible answer after
  any o(nR) expected comparisons, even knowing the five bases.

More generally any fixed lower coordinate bound l < 1/4 with
0 < l can replace 1/5, adjusting the constants. If a linear-cost
predictor on two complementary bases achieves any constant advantage
β > 0 over fair bits, we can use **l = 1/4 and four references**,
with constants depending on β. This uses the [two sampling
policies](../sampling/TILT_PAIR.md). The advantage hypothesis remains
open. Neither conclusion solves the comparison problem.

*After* paying for comparisons we can also insist on exact
agreement with **every common tight set** of the posterior. This
costs only O(1/R) expected exceptions to the coverage requirement
per comparison, as shown in Section 5.

The point compared with [twelve references](TWELVE_BASES.md) is to
charge for a recursive sample in an arbitrary interval minor. The
control holds even across cuts no algorithm knows how to find.

## 1. A local record with paid calls

Fix rational 0 < t ≤ 1/10. Use

    λ = 1+t,      d = t/32,      η = dt/4.

On any prior let V be the minimum expected cost of predicting a
full mask, paying

    wrong bits + a · ordinary comparisons + λ d Q,

where Q is the total size of exact requests. A request can be any
matroid on a subset of the labels in either orientation, returning
its optimum for the induced order. All queries are finite-valued
and repetitions can be pruned. The prices are analytical. The
actual algorithm will implement requests recursively.

Through size N ≥ 2 maximise (V−ηW)/n over matroids and priors, with
W the sum of marginal bit variances. Choose a so the maximum is d.
As in the local record argument this maximum is continuous in a,
zero at zero and above d at one. Indeed on a fair parallel pair
the only informative exact queries cost 2λd and the per-label
variance penalty is η/4. Put R = 1/a.

**Rate check.** The worst exact expected comparison rate through N
is Θ_t(R). It is at least dR by solving the maximiser directly.
Conversely finite minimax and rational approximation give a predictor
on every instance of size m ≤ N with expected bill at most
d(1+t/8)m on every order, using η/4 = dt/16. For expected errors e
and expected request size Q this implies

    e/d + (1+t)Q ≤ (1+t/8)m.

With fresh samples run [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
at rate t/8 after the prediction. The expected repair child size is
at most tm/4 + 16e/t = tm/4 + e/(2d). Including the paid requests
the total is at most (1−t/4)m. This follows already by multiplying
the preceding display by 1/(1+t) and adding tm/4. All requests and
repair children use at most m labels. Define the tree using exact
answers and fresh randomness at each call. The sum of expected
volumes is O_t(m), so the tree is finite almost surely and recursive
execution is exact. Ordinary work costs O_t(Rm) comparisons. Thus
failure gives R tending to infinity, for every fixed t.

**Local charge.** On the maximiser, after c expected comparisons
and Q expected paid labels, report q expected membership bits with
e expected mistakes. Then

    d q ≤ c/R + λ d Q + (2+η)e.                               (2)

Indeed force the guesses and solve the residual prediction game
under its conditional law. Each mistake spills at most one further
bit by [batch forcing](BATCH_SPILL.md). The child variances sum in
expectation to at most W + e by total variance and the Lipschitz
bound on Bernoulli variance. Subtract the parent value dn+ηW.
Paid calls of the child are legal parent calls. With no guesses,
using the posterior on the whole instance instead gives

    η E ‖p_after−p‖₂² ≤ c/R + λ d Q.

In particular the earlier small-set expansion applies. Solving the
restriction on m labels with ordinary comparisons only certifies
its nullity many losers. The reversed dual gives the other direction.
A circuit maximum takes one fewer comparisons than its size, hence
all circuits and cocircuits have size at least 1+dR.

## 2. Sample in any slice

Fix **arbitrary** disjoint S,X. In N = (M/S)|X put m = |X| and
b = r(S ∪ X)−r(S). Every certified loser of N is an original
loser except for at most r(S)−|G ∩ S| exceptions in total, by the
[slice inequality](LOCAL_RECORD.md#apply-the-charge-to-a-rank-interval).

Sample N at rate 1/(2λ), buy the exact restriction optimum and
[filter](../sampling/SAMPLE_CUT.md). The expected number q of
certified local losers less λ times the expected call size Q obeys

    q − λ Q ≥ m/2 − 2λ b + g m,

with g = 0. If the weak prediction hypothesis holds, use the
two sampling policies in the reversed dual of N instead, with
g = β²/32. In either case ordinary comparisons cost at most Lm
for a fixed L. Apply (2) with e ≤ f(S). Thus

    (1/2 + g − L/(dR)) m ≤ 2λ b + (2+η) f(S)/d.                (3)

For t = 1/10, g = 0 and L/(dR) ≤ 1/20 this gives b ≥ m/5 − H f(S),
with H = (2+η)/d. More generally take t small enough that
2λl < 1/2 + g, then R sufficiently large. This works at l = 1/4
when g > 0 and t ≤ g. Apply the argument also in the dual with
complementary marginals. Dual slack on the complement of S equals
f(S). We obtain the two inequalities

    r(S ∪ X) − r(S) ≥ l |X| − H f(S)      for X outside S,
    r(S) − r(S − Y) ≤ (1−l)|Y| + H f(S)   for Y inside S.       (4)

The same S pays for every choice of additions or removals. The
lower bound on the empty contraction alone would be insufficient.

## 3. A fractional basis in a box

Here is the geometric step for any fractional p satisfying (4).
Set C = max(1,2H) and define

    h(S) = min_T [r(T) + (1−l)|S−T| − l|T−S|].

This is submodular. The expression is jointly submodular in S,T
since each coordinate toll has off-diagonal sum 1−2l ≥ 0 and
zero diagonal. Take intersection and union of two minimisers.
Choosing T = S gives h ≤ r. Conversely, put X = T−S and Y = S−T
in (4). By submodularity r(T) ≥ r(S ∪ T)+r(S ∩ T)−r(S), so

    r(S) − C f(S) ≤ h(S) ≤ r(S).                              (5)

In particular h agrees with r on the empty and full sets.

For a normalised submodular function v write B(v) for the vectors
z with z(S) ≤ v(S) and equality on the ground set. Then B(h) is
exactly B(r) intersected with [l,1−l]ⁿ. The forward direction
uses T empty for singleton upper bounds and T full for complements.
The reverse follows by bounding z(S) through z(T) for every T.

Now Cp belongs to B(h+(C−1)r) by (5). This polytope is
B(h)+(C−1)B(r). For completeness, in any linear objective order
coordinates by decreasing coefficient. Taking successive increments
on this order attains the support maximum, since the increments
are feasible by diminishing returns and saturate every prefix.
The increments add, giving the same support function on both
compact convex sets. Write Cp = x+(C−1)y accordingly. Then

    x in B(h),       r(S) − x(S) ≤ C f(S) for every S.          (6)

This also explains the converse. Given (6), apply the coordinate
bounds to x on X and Y and its rank bound to the two changed sets.
This gives (4) with H = C. Thus the slice inequalities and existence
of an interior reference are equivalent up to a factor of two.

## 4. From every cut to the real order

Apply [face rounding](../cuts/FACE_ROUNDING.md) to x with k = 5
or 4 respectively. Each label occurs at least once and at most
k−1 times. For all A simultaneously, total gap is at most

    k C f(A) + 3√(nk C f(A)).

For a transcript with no paid calls, every set A filled by all
posterior answers satisfies f(A) ≤ ‖p_after−p‖₁. At cost c = o(nR)
the expected norm is o(n) by the squared movement bound. This works
for the maximum even if chosen after seeing all the answers in the
posterior support. To cover actual prefixes, split by linear
selection into a fixed number K of equal-sized quantile buckets.
All boundary prefixes are now filled for every posterior answer.
Between them the variation of f is at most ceil(n/K). Let R tend
to infinity first, then K grow. Jensen gives the claimed o(n)
expected maximum. There is no need to compute the actual optimum.

The reference bound holds on the same local record as (2).
For example, a procedure can use these references to choose a
single tiny experiment or to buy a smaller exact solve. A positive
expected gain d q − λ d Q − (2+η)e exceeding c/R even by a tiny
amount contradicts (2). The prefix promise holds with high
probability and cannot by itself justify ignoring failures on
the scale of such a tiny gain.

## 5. Change the references after a comparison experiment

Suppose c ordinary comparisons in expectation leave transcript T.
One can choose five new bases using T, with no further comparisons,
such that

* each fills every set filled by all posterior answers, exactly,
* the expected number of labels absent from all five or present
  in all five is O(c/R).

In the four-reference case replace five by four throughout. The
proof works more generally for any matroid N chosen from T on
the same ground, if its real optimum differs from G on e expected
bits. The references are now N-bases and the expected exception
bound becomes O(c/R + e).

For the first assertion take N to be the face containing just
the bases filling all the common sets. Indeed give one point per
set containing a label and maximise the total. The optima are
exactly those bases, since G fills all sets. This is a matroid,
the direct sum of the greedy slices at distinct score levels.
Minimising the real weights there still gives G. All choices can
use the known prior. One can also use the [compatible-order
face](../exchanges/FACE_COMPONENTS.md) independently of the prior.

Write k for the number of references. In N define

    U = max_X (|X| − k r_N(X)),    V = max_X (|X| − k r_N*(X)).

The **minimum** number of coverage exceptions is U+V. Indeed U
is the fewest labels missed by k bases, by matroid union followed
by extension, and V is the fewest common labels by duality. To
attain both at once take k parallel copies per label and the union
of k copies of that expanded matroid on the common expanded ground.
Its bases are precisely the selections decomposing into k bases
of N with distinct copy names. Run greedy on the union, taking
first copies before all intermediate copies, then last copies.
It maximises first copies and minimises last copies simultaneously.
Relabelling the copies of each element freely shows that these
counts are n−U and V, and greedy uses an initial segment per label.

Choose X maximising U and apply Section 2's procedure in N|X,
with no contraction. Every loser lifts to N and at most e expected
reports fail on transfer to G. In (3) the right side now has
additional c/(dR) for the preliminary comparisons and (2+η)e/d
in place of the slack penalty. The same argument as for (4)
therefore gives

    E U ≤ k [ c/(dR) + (2+η)e/d ].

Do this separately in the reversed dual to bound E V. This prices
the **joint** coverage loss across all simultaneously exposed
components without counting components or charging per boundary.

In particular the same bound holds for the expected maximum of
U+V over all exact ordered splits visible at the transcript, by
choosing a maximiser. It does not charge the sum over successive
rebuilds.

## 6. Keep the prefix guarantee too

Suppose c/R + e = o(n). We can choose the updated N-bases to
retain the o(n) expected maximum prefix gap in N. In particular,
taking N to be the common face gives all three properties at once.
In that case ranks of the actual prefixes agree in M and N since
G is a basis of both filling the prefixes in M.

At T take the set Z of exceptions of a minimum-exception list
from Section 5. Relax the coordinate interval [l,1−l] to [0,1]
at these labels, with l = 1/k. Now the box intersects B(r_N)
by averaging the list. Put y equal to the conditional membership
marginals of the answer in N and write f_T(S) = r_N(S) − y(S).

Conditionally define D to be the largest positive part of either
violation in (4), using r_N, f_T and the original H. Then

    E D ≤ c/(dR) + (2+η)e/d.

Indeed choose the worst direction and slice at each T, skipping
zero violations. Use Section 2 there. In expectation the mistakes
are bounded by E f_T(S) plus e, tracing the local errors first
to N and then to M. The preparation is charged once in (2).
As in (3) divide by 2λ ≥ 1, keeping the coefficient H on the
slack. This proves the claim even though the worst slice depends
on the transcript.

Use the relaxed endpoints in the coordinate tolls defining h.
This only increases h compared with the unrelaxed formula.
The proof of (5) now gives

    r_N(S) − C f_T(S) − 2D ≤ h(S) ≤ r_N(S).

The nonempty intersection with the box ensures exact equality
at the empty and full sets. Thus Cy belongs to the base polytope
for h+(C−1)r_N+v where v is 2D on every nonempty proper set
and zero at the two endpoints. This v is submodular. Decompose
as before, obtaining x in the relaxed box with

    r_N(S) − x(S) ≤ C f_T(S) + 2D.

Face rounding keeps coverage off Z. Its bound applies to all
sets, so it remains to control E max_prefix f_T. Prepare a fixed
K-quantile grid after T. The new posterior means of the N-answer
differ from those of G by at most e in expected one-norm, at
either stage. The two means for G differ by o(n) in expected
one-norm by the movement bound and the triangle inequality.
Every grid boundary fills its rank in N for each order still
possible, so the maximum f_T on those boundaries has expectation
o(n). Interpolate and let K grow as before. This proves the claim.

[Lean](../../LinearMatroid/PaidBox.lean) checks the recursive budget,
filter and clipping inequalities, coordinate submodularity and the
two numerical cutoffs. It also checks the additive cut, coverage
counts and boundary arithmetic in the adaptive extension. The
local record, polyhedral argument, matroid union step and comparison
algorithm composition are written proofs.
