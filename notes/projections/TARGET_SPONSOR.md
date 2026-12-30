# Sample the labels we hope to win

[One prescribed extension per target](CIRCUIT_SPONSOR.md) permits any fixed number of extra rows and covers short circuits behind a hidden contraction.

[Structural row nominations](PIVOT_CUT.md) use an unweighted greedy completion. A rank cut bounds losses without a supplied matching.

The [depth cap theorem](BATCH_CAPS.md) tested a reference basis by
sampling its rows. That can give a score of zero when a candidate
correctly predicts many **replacements**. Instead sample the names
of the proposed winners. Let each sampled name suggest which rows
to release. Different candidates can use different suggestions for
the very same name. Only the sampled names need a common price order.

## A menu of rules

Minimise in strict order on an arbitrary matroid with n labels.
Put ℓ = ceil(log₂(2n)), p = K/ℓ and m = pn. Sort directly for
bounded n with p ≥ 1. Otherwise sample each ground label independently
with probability p, obtaining S.

Each entry in a menu of size at most exp(Dn/ℓ) gives a basis B
and a rule R(S) ⊆ B. The menu is fixed before sampling. Evaluating
a rule may use the sorted order of S and public information, with
no additional comparisons. Require, for fixed constants b,D,

    |R(∅)| ≤ b m,
    |R(S+x) − R(S)| ≤ 2,      |R(S) − R(S+x)| ≤ b.

For instance give every name two proposed rows and take the union
of all suggestions on S. Arbitrarily many names can suggest the
same row. Or use just the suggestions of the cheapest k sampled
names. This can revoke both suggestions of a previous name.

Write F_B(U) for the free greedy winners after contracting B−U,
retaining all outsiders. Let

    Z(S) = |S ∩ F_B(R(S))|.

For the benchmark we may select an entry and an arbitrary hidden
U ⊆ R(S) after seeing everything. Put

    loss(S,U) = |F_B(U) − S|.

**Theorem.** For fixed C,D,b,ε > 0 and all sufficiently large
constant K, in expected O(n) comparisons we can certify a subset W
of the true optimum with

    E |W| ≥ E [max { |U| : entry listed, U ⊆ R(S),
                         loss(S,U) ≤ Cn/ℓ }] / p − εn.          (1)

The maximum includes zero. All costs are on each fixed price order.
Menu preparation is separate. The work other than comparisons can
be exponential. In particular a linear-in-m expected maximum on the
[five-base instances](../prediction/WIDE_CAP.md), with a fixed
positive fraction for sufficiently large K, would suffice for the
general linear bound.

For the old theorem use R(S) = B ∩ S and U = X ∩ S. Then the
loss is at most d_B(X) by persistence under enlarging the release.
More generally, for a prescribed injection f from a row set X to
ground labels, let each f(i) sponsor row i. The criterion tests
whether releasing a random T ⊆ X produces mostly winners in f(T).
This is a statement about the sampled release. Agreement on X
alone need not survive restriction.

## An example with no winning reference rows

Take r independent unit rows over the reals and another copy of
each as an outsider. Add k = floor(r/log₂(2r)) extra columns such
that projection onto any s coordinates gives rank min(s,k) on the
first min(s,k) columns. For example use successive powers starting
at zero of r distinct positive numbers as the columns of a
Vandermonde matrix. Price the extra columns first in that order,
then the copies, then the rows.

With the unit rows as B every nonempty release loses every row.
All releases of size at most k together report only the k extra
columns. Let each copy sponsor its own original row. For U=R(S),
the first min(k,|U|) extra columns win, and all remaining free
winners are sampled copies. Thus loss ≤ k and E|U| = pr. This
distinguishes the benchmarks on the **same** B. This particular
instance also has an easy alternative reference basis of copies.

## Screening without sorting the released rows

Work on |S| ≤ 2m, sorting the entire ground on overflow. For every
entry try all U ⊆ R(S). Since |R(S)| ≤ (b+4)m we still have
exp(O(m)) states. The price order on U is generally unknown.

In Q = M/(B−U) take the greedy basis T of the restriction to S,
ignoring contracted loops. Extend T to a basis of Q using a set P
from U. This is unweighted since U spans. In particular P is
disjoint from S. Contract P too. Now T is a sorted basis of the
remaining problem, exactly the input needed by the cap procedure.

Let d be the outsider count against T in this last problem. Then

    |P| ≤ loss(S,U),       d ≤ loss(S,U).

Indeed |T| ≥ |S ∩ F_B(U)|. Every sampled label outside T was
already spanned by earlier T labels or contracted, so cannot win.
Every free winner after the extra contractions still wins on
releasing U. This proves the two bounds even for dependent targets.

Apply the [shared depth cap procedure](BATCH_CAPS.md#the-last-depth-and-shared-comparison-cost)
with row set T. Use its validation scan to certify a score at
least |T| minus seeds, validation additions and validation skips.
All these row wins count towards Z(S) by release monotonicity.
The common sorted array is S, even though the chosen T and the
competitors vary by state. For a maximising benchmark state the
expected seed count and discounted hits are O(Cn/ℓ). The same
caps and validation tolerances give a selected lower bound L with

    E L ≥ E max |U| − O(Cn/ℓ) − ηm − o(m)                       (2)

for any fixed η > 0. This includes the cost |P| in the O term.
Use zero on abstention or overflow when analysing L.

## Transfer to a fresh sample

For a fixed entry, changing one sample bit changes Z by at most
c = max(3,b). Indeed enlarging a release preserves all free winners
and adds one per new row. Comparing both releases to their union
bounds each directed difference of their answers by the corresponding
directed difference of releases. The sample itself gains one name.

Consequently the probability that Z exceeds its mean by ηm is at
most exp(−Ω_{c,η}(m)). For completeness reveal the independent
sample bits in order and use the martingale of conditional means.
Each increment is (bit−p) times a difference of magnitude at most c,
so the conditional second moment is at most pc². For 0 < λ ≤ 1/c
use exp(u) ≤ 1+u+u² on |u| ≤ 1. Iterating the resulting moment bound
gives exp(−ληm+λ²mc²) for the upper tail. Choose λ sufficiently
small. A union bound with K large makes the estimate simultaneous
over the **entries**, regardless of which hidden subsets were tried.

For the selected entry draw an independent sample S' and compute
R(S'). Its expected size is O(m), and on |S'| ≤ 2m the exact
F_B(R(S')) costs expected linear comparisons by [adaptive set
minima](RELEASE_SCREEN.md#cashing-out). Sort the full input on
overflow. Compute the union of the answers after releasing at
most two additional rows in expected linear further comparisons
by [the pair algorithm](PAIR_ENERGY.md#getting-the-reports).
All these labels win globally.

This union contains every x that wins in F_B(R(S'+x)). In fact
the latter release is contained in R(S') plus at most two rows,
even when the rule also revokes releases. The indicator of this
event ignores the x coin. Thus the expected number of distinct
reported labels conditional on the selected entry is at least

    Σ_x Pr[x ∈ F_B(R(S'+x))] = E Z(S') / p.                     (3)

No algorithm has to evaluate the rule on S'+x for each x. Its
hypothetical evaluation could use comparisons we never make.
The simultaneous upper tail gives E Z(S') ≥ L−ηm for the selected
entry on the good pilot event, where this expectation averages
over S' only. Since L ≤ 2m, failure costs o(m) in expectation.
Combine (2) and (3), then take η small and K large for (1).

[Lean](../../LinearMatroid/TargetSponsor.lean) checks the gated
sampling identity, the reporting implication and score sensitivity
from monotonicity and exact release sizes. Concentration, padding
and the full reduction are written arguments. [Executable checks](../../scripts/check_target_sponsor.py)
enumerate all samples on small binary inputs, including rules that
revoke releases.
