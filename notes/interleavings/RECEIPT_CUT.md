# A sharp random cut estimate for incomplete exchange evidence

[Dependent predictions](RANK_COLOURS.md) allow arbitrary source
masks and unequal ranks, with a signed correction for the missing
rank. This gives a rank approximation theorem for shallow quotas.

Suppose we intend to certify only some comparisons between a basis
B and outsiders D. How many outsiders might still win together?
[Joint promotions](TREE_PEEL.md) gives an exact sequence test.
Here is a constant-factor estimate by a single random rank query
when sources have bounded overlap. Group sizes can be arbitrary.

Work on B ∪ D. Group targets D into disjoint sets Dᵢ. Require all
sources Rᵢ ⊆ B to precede every member of Dᵢ. A source occurs in at
most d groups, d ≥ 1. Let b be the **maximum** number of outsiders
winning under these constraints. This is a worst case over orders,
with no distribution on the weights.

Select groups independently with probability p, 0 < p < 1. Write
T for the selected indices. Take unions D_T and R_T and measure

    f(T) = r(R_T ∪ D_T) − |R_T|.

**Theorem.** For every matroid,

    p (1−p)^d b ≤ E f(T) ≤ max_T f(T) ≤ b.

The leading factor is best possible for this statistic, even on
binary matroids and even if every requested pair is a feasible
exchange. At d=1 fair coins give factor four. In general take
p=1/(d+1) for factor at most e(d+1).

The query involves neither a greedy solve nor weights. The expectation
can be evaluated for free in our model. This is useful when choosing
which comparisons to **omit**. It also supplies a concrete obstruction
to any proposed bounded-overlap plan with large promotion cost.

## Proof

For the upper bound put R_T first, then D_T, then the rest of B,
then the remaining targets. This realises at least f(T) promotions.

For the lower bound fix an order attaining b. In this order scan all
sources and just the selected targets. Each of the original b target
winners still wins when retained, by diminishing returns. The rank
is unchanged, so the expected number of losing sources is at least pb.

Look at a source x just as it is scanned. **Its loss is independent
of the entire vector of coins of groups requiring x.** None of
their targets could have appeared yet. Therefore with probability
at least (1−p)^d conditional on loss, x is outside R_T.

Finally at most f(T) losing sources are outside R_T. Starting with
R_T ∪ D_T, insert the remaining sources in scan order. A source
that lost still adds no rank, since all its earlier competitors
are present. The final rank is |B|. Thus at least |B − R_T| − f(T)
remaining sources must add rank. This proves the estimate.

The same proof works with different independent probabilities pᵢ.
For an extremal order write wᵢ for the count of target winners in
group i, and ℓₓ for the probability source x loses in the thinned
scan. Then

    E f(T) ≥ Σₓ ℓₓ ∏_{i requiring x} (1−pᵢ),
    Σₓ ℓₓ ≥ Σᵢ pᵢ wᵢ.

In particular for equal probabilities we may ignore h high-degree
sources and use (1−p)^d (pb−h). This can be useful for a few hubs.

## Tight examples

Take h > d basis vectors x₀,…,x_{h−1} over the binary field. Use
cyclic subscripts. Group i has one target and asks for d sources,

    Rᵢ = {xᵢ,…,x_{i+d−1}},     yᵢ = xᵢ + … + x_{i+d}.

All requests are genuine fundamental exchanges. Order the first
h−d groups consecutively, inserting their still missing sources
just before their target. Each yᵢ introduces a fresh coordinate
i+d, so b ≥ h−d. Finish with all missing sources, then targets.

Modulo R_T each selected yᵢ reduces to x_{i+d} or zero, and the
nonzero coordinates are distinct. It contributes exactly when i
is selected and i+1,…,i+d are all unselected. Hence

    E f(T) = h p (1−p)^d.

Let h grow with d fixed. In particular increasing d cannot in
general be dealt with simply by choosing a better common p.

## Using the estimate to choose comparisons

For instance, fix a prior on orders and a public collection of
disjoint target groups with potential sources outside them. Suppose
the same groups work for all orders but the required sources can
change. For each order use only true winners as sources and true
losers as targets, omitting the other labels from their respective
roles. Extend the sources to the full winning basis as unused rows.
One may restrict groups to arbitrary subsets of eligible targets
in that order. Each proposed comparison must actually be available
from the procedure being analysed, up to its exceptional set.

For a fixed order and group selection T, adding a new source x
required by a selected group decreases f(T) by **one** exactly if
x was not already requested by T and is spanned by R_T ∪ D_T.
Otherwise the decrease is zero. This gives an explicit marginal
score for restoring or deleting a request to an entire group.
Scores must be recomputed as the plan changes. For example two
new sources can be useful together when neither alone helps.

For constant d, replace the unknown b in the
[posterior test](TREE_PEEL.md#a-sufficient-condition-for-linear-comparisons)
by E_T f(T) / (p (1−p)^d), taking the expectation separately for
each order. The exceptional rank charge is added **after** this
estimate. A high score suffices for learning. A low score can
reflect slack in the estimate. Finding a good plan for arbitrary
priors is still open.

## Verification scope

[ReceiptCut.lean](../../LinearMatroid/ReceiptCut.lean) proves the fixed-cut
rank charge, conservation of source losses, blindness to incident
coins, and an aggregated bound for inclusion probability 1/(c+1)
and 2d ≤ c+1. Its theorem `cut` bounds expected selected target
winners by twice expected f, using a union bound for exposure.
At d=1 and c=1 this gives the needed factor two before accounting
for retention. The averaging over original winners, the sharper
product formula and tight examples above are written proofs.
