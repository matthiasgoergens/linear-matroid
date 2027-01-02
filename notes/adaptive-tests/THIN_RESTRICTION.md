# A prediction that can be contracted after deleting its exceptions

[Sampling at matched rates](../sampling/MATCHED_RATES.md) lowers the two-base
retention requirement to 72.7% in expectation.

[Optimal retention](BUCKET_RETENTION.md) has a closed formula for
ordered buckets. General comparison transcripts can guarantee 99%
correctness while failing to identify even one retainable label.

Let M have rank r on n labels, with a hidden strict cheap-first order.
Choose a predicted set Y and name a subset I of it. Write X = E − Y.
We require just this:

    I consists of winners when the available labels are X ∪ I.       (1)

So we can temporarily delete Y − I. Even the labels in I need not
win in the full problem. The [matching construction](SPLIT_ROUTES.md)
supplies exactly such an I, of size the sum of its local rank gains.
Unlike an estimate of the number of mistakes, (1) tells us which
minor to use next.

**Two sufficient conditions for expected linear comparisons.** In
each case the guarantee is on every fixed weight order. The procedure
producing Y and I must use expected linear comparisons, must always
satisfy (1), and the constant ε > 0 is independent of n.

* **Two bases only.** On every input partitioned into two disjoint
  bases, choose |Y| = r with E|I| ≥ (3/4 + ε)r.
* **Several densities.** On every input with rank fraction ρ = r/n
  in [1/4,1/2], choose |Y| = r with E|I| ≥ (ρ + ε)r.

Either condition would suffice on its own for arbitrary matroids.
The second asks to beat the mean overlap of a uniformly chosen r-set
with a fixed basis by a constant fraction of r, but requires the
named subset to satisfy (1). Ordinary prediction accuracy alone
does not give this certificate. Neither condition is established
here for all required inputs.

## What survives

Form the ordinary minor

    N = (M / I) restricted to X.

Every loser of N loses globally. Indeed any global winner in X stays
a winner on restricting to X ∪ I. Its greedy basis contains I, so
contracting I preserves all other decisions in that restriction.
This argument also works simultaneously after restricting X to any
subset. In particular

    rank(N) ≤ r − |I|,      |N| = n − |Y|.

For instance with rank one on three parallel labels ordered a,b,c,
choose Y = {a,b}, I = {b}. Deleting a makes b win. Contracting b in
that restriction proves c loses globally even though b does too.
The example illustrates the general rule with unrestricted |Y|.

This operation can be repeated. Rejections lift through the chain.
Keep all labels removed along the way undecided, including I itself.
Once we have actual rejections, delete only those in the original
problem. A dual invocation reverses weights and reports winners.

## Paying for a sample

On any such descendant with m labels and rank s, buy one exact
recursive call on a fair half restriction. The [ordinary sampling
filter](../sampling/SAMPLE_CUT.md) certifies at least m − 2s expected rejections
using expected O(m) additional comparisons. The expected size of
the paid call is m/2. Thus the expected number of decisions minus
the expected size paid is at least

    m/2 − 2s.                                                   (2)

For the two-base condition start with m = r after applying (1).
The expected rank is at most (1/4 − ε)r. The expected surplus in
(2) is at least 2εr. No concentration or detection of a good draw
is needed.

To get a step on an arbitrary input of size n₀, use the
[two-basis reduction](../projections/PARTIAL_STEP.md) with n₀ ≤ 4r. It needs
**winners** of the padded problem, so use the procedure and sample
on its reversed dual. That dual is again two bases. Its rejections
are real winners of the padded input, never dummy copies. Therefore
the step has expected surplus at least εn₀/2.

## Trading a weaker fraction for a wider range of inputs

Start with the orientation of rank at most n/2. Assume the
several-densities condition. We can reduce ε to at most 1/8.
For ρ in [1/4,1/2] the child rank fraction satisfies

    E ρ' ≤ (ρn − (ρ+ε)ρn)/((1−ρ)n)
         = ρ − ερ/(1−ρ) ≤ ρ − ε/3.

We know both ranks without comparisons. Repeat with fresh coins
until the fraction drops by at least ε/6. The probability of
success per attempt is at least ε/6 since the drop is at most one.
Every trial is on the same instance and no call is paid in this
stage. The expected comparison cost is O_ε(n) and at least half
the labels remain on success.

At a fraction in (1/4 − ε/12,1/4), first **raise** the rank to
ceil(n/4) by allowing that many extra units of nullity relative to
the old rank. Precisely, for d = ceil(n/4) − r use the matroid with
rank on A equal to min(|A|,r_M(A)+d). Its independent sets have
nullity at most d. Heredity follows from monotonicity of nullity.
For augmentation, a smaller set with slack accepts any new element.
At capacity a larger feasible set has higher rank, hence supplies
a rank increase. Every old greedy winner still wins, since when
old rank increases both arguments of the minimum increase by one.
Thus new rejections still lift. With n ≥ 24/ε this raises the fraction
by at most ε/8. A successful step therefore drops the original
fraction by at least ε/24. The lifted fraction is at most 1/2.

Stop when the fraction is at most 1/4 − ε/12. Throughout, each
successful step drops it by at least ε/24 and keeps at least half the
labels. After at most ceil(12/ε) successes the remaining size m is
at least 2^(−ceil(12/ε)) times the starting size. The filter now
gives expected surplus at least εm/6. If a current size ever falls
below 24/ε, the original size is bounded in terms of ε only, so sort
the original input instead.

More generally the drift argument only needs X to retain a constant
fraction of the labels and E[|I| − ρ|Y|] ≥ εn. Indeed the actual drop
is at least (|I| − ρ|Y|)/|X|. Retry until the numerator is at least
εn/2, which happens with probability at least ε/2. This permits
variable prediction sizes.

## From surplus to exact optimisation

Both constructions spend expected O(n) comparisons locally and give
an expected surplus of at least cn on an n-label input for a fixed
c > 0. Recurse on the paid sample and on the original input after
the certified decisions. The expected sum of child sizes is at most
(1−c)n. Generate the tree first with exact mathematical answers,
omitting empty calls. Conditional on each input use fresh coins.
Expected total size is at most n/c by geometric summation, so the
tree is finite almost surely and the actual recursive execution has
expected linear comparison cost.

## Application to matching

On two bases a cheap matching prediction with expected total
[local deficiency](SLOT_PACKING.md) at most (1/4 − ε)r suffices.
This allows nearly n/8 misses with the additional structure of (1),
compared with n/24 in the [ordinary prediction criterion](../repair/SQUARE_REPAIR.md).
Across densities the sufficient deficiency is (1−ρ−ε)r. Any exact
method to produce the matching optimum is allowed, including the
[sparse transversal algorithm](ADAPTIVE_BALLS.md). The rank tests
and selection of I from the diagonal blocks are unweighted.

[Lean](../../LinearMatroid/ThinRestriction.lean) proves the survivor transfer
by comparing greedy counts on the actual cheaper tails, and checks
the cleared rank inequality. The sampling, density iteration and
expected recursion arguments are written proofs.
