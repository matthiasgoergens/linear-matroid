# Choosing the better direction at no asymptotic cost

[Choosing forecasts on nested samples](MENU_RETURN.md) recovers
every minimum-error option in each of many menus.

Suppose we could see the weights and choose, for each element separately,
whether to test it in the matroid or in the reversed dual. We can match
the [one-sided closure bound](CLOSURE_SPAN.md#first-solve-the-one-sided-problem)
for the best such choices **without knowing them**. This removes the
extra logarithms in [choosing on one sample](CHOICE_SPAN.md).

## Theorem

There are m ≥ 1 labels counting keys and targets separately. Roles can
overlap. Use a strict weight order with public tie breaks. Each target
has between one and s options, for fixed s. An option specifies a public
subset of keys, a direction and a closure operator c on those keys.
The qualifying set P contains the keys of the subset cheaper than the
target, or dearer for the reverse direction. We want H ⊆ P such that
c(H) = c(P), for **any one option per target**.

Scan P from its extreme towards the target. A subsequence is legal
when each member is outside the closure of those previously taken.
Write

    kₓ = min over options at x of the maximum legal subsequence length,
    K  = Σₓ kₓ.

There is an always correct algorithm costing, on every order, expected

    Oₛ(m log₂(2+K/m))

weight comparisons. Structural computation is free. Neither K nor
the best options are supplied. Already with one option this order of
growth is sharp in general. Use disjoint cliques of size b ≥ 2,
one target per key, asking for every cheaper clique neighbour with
the identity closure. Then K/m = Θ(b) and the reports sort each clique.

For an n-label matroid take two options per element x. On cheaper keys
use the test that they span x. On dearer keys use the analogous dual
test. Either one determines membership in the minimum basis. Close S
by adjoining every key whose addition cannot affect the chosen test
on **any** superset of S. See [semantic redundancy](CHOICE_SPAN.md#application-to-matroid-optimisation)
for the closure proof and how to use preliminary comparisons. Thus
linear total minimum length gives exact expected linear comparisons,
even if a few lengths are large. For example n/log n targets with
length log n and the rest bounded now fit the linear budget.

The theorem does not bound K by O(n) universally. Middle elements
of an unprepared balanced uniform matroid have both lengths linear.
The limit here concerns this parameter. Selection itself is linear.

## Sampling when the sample has a short description

Fix a closure c, a finite qualifying population P and an independent
p-sample S of P, 0 < p ≤ 1. Let g(S) be the minimum size of a subset
of S generating c(S). For every integer r ≥ 0,

    E[ |P − c(S)| · 1{g(S) ≤ r} ] ≤ (1−p)(r+1)/p.             (1)

This is a truncated expectation. Conditioning on having a small
generator could make the number of surprises very large.

Flip each absent key into the sample. The left side equals (1−p)/p
times the expected number of sampled keys y satisfying both

* y lies outside c(S − y),
* S − y has a generator of size at most r.

If there is one such y, fix its generator and add y. These at most
r+1 keys span S. They must contain **every** key satisfying the
first condition, since otherwise S without that key still spans it.
This proves (1). Even extensivity and monotonicity suffice here.
In applications the event charged may depend on the whole computation,
provided it implies the small generator condition.

## A rule for keeping options

Trim every exact answer to an inclusion-minimal generating subset of
its returned keys. Its size is at most that option's original legal
length. Indeed each retained key escapes the closure of all the other
retained keys by idempotence and minimality, so any ordering is legal.
We never have to compute the smallest generator.

At depth j put Aⱼ = 4^(j+1). Score a trimmed answer by its size plus
one. Sort the at most s scores by free work. Keep the initial group
up to the first consecutive ratio strictly greater than Aⱼ, keeping
everything if there is no such gap. Then

1. every retained score is at most Aⱼ^(s−1) times the minimum,
2. every discarded score exceeds Aⱼ times **every** retained score.

These two inequalities pay for two different situations during repair.

## Descent and return

First guess an integer D ≥ 1 with K ≤ mD. At depth j use

    hⱼ = D 2^j,       bⱼ = hⱼ (Aⱼ+1)^s.

Start with all keys and all targets. For each active target try
all its original options on the current keys by the
[capped scan](CLOSURE_SPAN.md#a-stopping-key-certifies-a-long-subsequence)
with cap bⱼ. This gives either an exact generating list of fewer
than bⱼ qualifying jumps or a timeout proving a qualifying legal
subsequence of length bⱼ. The stop and jumps are compared to the
target together. Trim completed answers.

* If all options completed, apply the keeping rule and return those
  answers for this target.
* If some timed out but the smallest completed score is at most hⱼ,
  use bⱼ+1 as each timeout score. Apply the same rule. No timeout
  can survive by property 1. These scores are lower bounds on the
  corresponding full legal lengths plus one.
* Otherwise pass the target with **all** its options to the child.
  Here kₓ ≥ hⱼ. Use one common independent fair thinning of the
  current keys for all such targets.

On return, for each option the child retained, test every current key
in its public subset outside the child's span against its target,
guessing it does not qualify. Learn one [graph with guesses](BUCKET_GRAPH.md)
at this level. For duplicates choose a single occurrence's guess.
Adjoin all qualifying replies to each corresponding answer. This
spans the current qualifying set by monotonicity and idempotence.
Trim and apply the keeping rule again. Discarded options stay gone
on all further returns. At the root take any retained option.

Every return therefore supplies at least one exact answer. Even an
underestimate of D preserves correctness. The recursion ends because
hⱼ eventually exceeds every legal length.

## Paying for a mistaken discard

Fix the input and one target. Pick a best option o for analysis.
Pre-draw the nested samples at every depth, even at unused levels.
Write Pᵢ for the qualifying set at depth i for the particular option
being charged. At the return to depth j its wrong guesses are

    |Pⱼ − c(Pⱼ₊₁)|

if retained by the child, and zero otherwise. We bound this cost
without conditioning on which options were retained.

**If o is still present in the child output**, the retained score
is at most Aⱼ₊₁^(s−1)(kₓ+1) by property 1. Apply (1) from depth j
to j+1 with p = 1/2 and r equal to that bound minus one. This costs
at most Aⱼ₊₁^(s−1)(kₓ+1) in expectation including the event indicator.

**If o was discarded at depth t ≥ j+1**, every still retained option
had score strictly below (kₓ+1)/Aₜ at depth t by property 2. This
also holds when o timed out. The deeper sample Pₜ is contained in
Pⱼ₊₁, so charging all the way back to Pₜ can only increase the count.
Conditional on Pⱼ alone this is a 2^(j−t) sample. Apply (1) with
r+1 = floor((kₓ+1)/Aₜ), omitting impossible events where this is zero.
Even summed over all possible discard depths the expected charge is
at most

    (kₓ+1) Σ_{t≥j+1} 2^(t−j) / 4^(t+1) ≤ kₓ+1.

This is why the gap grows with depth. A bad choice on a very thin
sample has to come with a correspondingly smaller generator. No
probability estimate for choosing the right option is required.

## Total comparisons

The expected number of keys at depth j is at most m/2^j. For j ≥ 1
at most K/hⱼ₋₁ ≤ 2m/2^j targets arrive. The expected active size is
therefore at most 3m/2^j. The capped scans and target comparisons
cost Oₛ(log₂(2+D)+j) per active label in expectation by the capped
scan bound, since log₂ bⱼ = Oₛ(log₂(2+D)+j).

Summing the two repair charges over all original targets and options
gives at most s (1 + 4^((j+2)(s−1))) (K+m) expected wrong guesses at depth j.
For u active labels and w errors the graph algorithm costs expected
O(u log₂(2+w/u)) with fresh coins. This function is jointly concave
and increasing, so the expected return cost is

    Oₛ((m/2^j) (log₂(2+D)+j)).

Summing gives Oₛ(m log₂(2+D)). For unknown K try D = 2^(2^i),
i = 0,1,… with fresh coins and budgets Cₛ m 2^i. Once D suffices,
Markov bounds each timeout probability by 1/4 for large enough Cₛ.
The budgets double, giving the stated expectation.

## Verification

[Lean](../../LinearMatroid/ChoiceReturn.lean) proves (1) for reciprocal
integer p, including the biased coin flip identity and reverse count,
and the gap threshold lemma. [Exact repair](../../LinearMatroid/ChoiceSpan.lean)
was proved separately. The recursive composition and cost analysis
are written proofs. [The small tests](../../scripts/check_choice_return.py)
exercise the two-option case with direct greedy stops and check (1)
by exhaustive sampling on three keys. The efficient batched scan
may use a legal subsequence stop before the greedy cap is reached.
