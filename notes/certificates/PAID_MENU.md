# What would decide linear comparisons?

[Learning a hidden flat](FLAT_MENU.md) allows a linear number of paid deletions generated in O(n/log n) steps in a public closure system.

[A short adaptive sequence](RANK_PILOT.md) of O(n/log n) set extrema costs expected linear comparisons and lets menu tests bound rank instead of counting competitors.

For the Las Vegas question one can use a finite game at each size.
There is also a relaxation in which the player gets advice **after**
stopping. The advice can name a plan, exceptional keys, the useful
targets and a separate local choice for each of them. The player
never sees the advice. We show that this changes neither answer to
the asymptotic question. All costs below count weight comparisons.

## A test with a hard stop

Use the [five-base reduction](../prediction/WIDE_CAP.md). Take rank h
on n = 5h labels, with 2|X| ≤ 9r(X) for every nonspanning X.
Minimise with strict prices. At a partial order P let

    f(P) = max_A (number of forced winners after deleting A − |A|).

For x outside A, collect all other surviving labels except the known
successors of x. Count x exactly when adding x raises the rank of
this set. Indeed all these labels can precede x together in a linear
extension (place deleted predecessors as needed). Thus f depends only
on the public matroid and P, lies in [0,h], and gives a certificate
even on orders outside the support of any prior.

For an integer L ≥ 1 define V_L(M) as follows. Minimise over priors
on strict orders the maximum expected f(P)/h attainable with at most
Lh comparisons on every path. For a fixed prior the maximisation
has an exact recursion. Stop for f(P)/h or try any incomparable pair,
take the conditional average of its two child values with one less
comparison, and maximise. Skip zero-mass branches in the average,
keeping P alone for certification. Equivalently minimise a scalar
bounding the payoff of each deterministic tree, a finite rational LP.

* **Yes** iff some L has inf_M V_L(M) > 0. Minimax gives a random
  tree with expected gain at least δh on every order. Gain is bounded
  by h, so gain at least δh/2 occurs with probability at least δ/2.
  Retry and apply the five-base theorem. Conversely truncate a linear
  expected-cost exact solver at twice its uniform budget.
* **No** iff there are M_i and priors where every tree of depth ih_i
  gets expected gain at most h_i/i. These sizes must diverge by
  sorting. This quantifies over adaptive comparisons, even ones
  between labels with no known exchange. A lower bound on finding
  witnesses by a particular scan does not meet this test.

Equivalently the negative side needs a family of upper bounds on
the recursion. Assign a potential to each positive-mass state and
remaining budget. Dominate the stopping payoff and every conditional
average of child potentials, with root value tending to zero at those
budgets. Induction proves sufficiency and the optimal values prove
necessity. A finite computation alone gives no uniform bound in h.

## A relaxation with hindsight

A concrete way to try the positive side is to spend the budget
preparing a menu. The following selection theorem applies on any
n labels. Put ℓ = ceil(log₂(2n)). Fix constants B,C ≥ 0, positive
integer a, integer d ≥ 0 and error ε > 0.

* List at most exp(Bn/ℓ) plans. Plan i pays for a public deletion
  Aᵢ and names target labels outside it. Each target x has up to a
  options. An option names keys U outside Aᵢ and different from x,
  and a downward-closed family of acceptable subsets of U, each of
  size at most d. An option passes if its remaining keys cheaper
  than x form an acceptable set. Roles may overlap across targets.
* Score a plan by the number of distinct passing targets (any option)
  outside a further deletion H, minus |Aᵢ|. Allow |H| ≤ min(Cn/ℓ, εn/10) outside
  Aᵢ. Let OPT be the best score with hindsight, allowing abstention
  for zero. The benchmark does **not** pay for H.
* In expected O(n) comparisons on **each** order we can return a
  plan, additional deletion K and certified passing targets D outside
  both deletions with

      E[|D| − |Aᵢ| − |K|] ≥ OPT − εn.

  We too may abstain. Certification holds on every completion. The
  constants depend on the fixed parameters. Structural work may be
  exponential. Earlier comparisons may determine the entire menu.

For the matroid application put N = M \ Aᵢ. An option may name a flat
F of N avoiding x, take U to be everything outside F except x, and
allow S of size at most d if x is not spanned by F ∪ S in N. This
condition is hereditary. All surviving cheaper elements are in F ∪ S,
so x wins. This allows many earlier elements in F, and their identities
are immaterial. At d = 0 a hyperplane gives the usual cocircuit test.

For example choose a small group within a reference basis and
contract the other basis elements.
Take F to be the closure of the contracted elements. In a rank-two
quotient a target can tolerate one cheaper nonparallel element.
Different targets can use different groups and bases.

Thus a menu with expected OPT ≥ δh on every five-base input suffices
if preparation takes expected O(h) comparisons. Take ε < δ/10 and
retry for gain at least δh/4. Conversely an exact solver can name
one plan using the winning basis and its fundamental cocircuits.
In particular on the negative sequence above **every** preparation
of fixed linear cost and fixed parameters must have E OPT = o(h).
Otherwise the selector would attain linear expected gain on a
subsequence. Truncate at a sufficiently large constant times h,
losing at most h times the timeout probability. The same argument
works for a preparation designed for that prior alone.

This last restriction is substantive. Even selecting all the useful
rows, choosing their options and naming H with hindsight must fail.
It is still open how to prepare such plans in general.

## How much extra information would a hard prior require?

This gives a test even for advice with no worst-case length bound.
On the negative sequence let Z be the public transcript after any
fixed linear budget, including public coins. Let W be the true order.
An adviser seeing W and Z names **one** plan J as above. Fix a,d,C.
Suppose its hindsight score reaches δh with probability at least p,
for fixed δ,p > 0. Use ε < δ/10. Then in nats

    I(W ; J | Z) = ω(n/ℓ).

Indeed for each (W,Z) write q for the probability of reaching δh
with an independent plan from the conditional law of J given Z.
For every fixed B > 0,

    Pr[q ≥ exp(−Bn/ℓ)] → 0.

Otherwise draw floor(exp(Bn/ℓ)) such plans independently given Z.
On the indicated event the menu succeeds with probability at least
1−exp(−1/2) for large n, contradicting the negative sequence.
These are public draws using the prior, with no access to W.
Equivalently one may choose the best menu for each transcript.

On the complementary event let s be the actual adviser's conditional
success probability given W,Z. By grouping the conditional KL
divergence into success and failure it is at least s ln(1/q) − ln 2,
using zero for the product when s = q = 0. Average there and use
nonnegativity elsewhere. This gives at least

    (p − o(1)) Bn/ℓ − ln 2

for every fixed B, as claimed. The adviser need not identify a single
passing row, option or exceptional key. The entropy of the whole
answer can be linear, so this leaves room for a hard prior. It suggests
looking for a *correlated* plan needing little information conditional
on the comparisons, even when the optimum itself is still uncertain.

## Proof of selection

We extend the [capacity menu](CAPACITY_MENU.md) with local choices,
arbitrary hereditary tests and a fee that can consume most of the
useful rows. Fix rational 0 < η < min(ε/10,1/10). Choose an integer
j ≥ 400a/η and ρ > 0 so 4(d+1)(j+1)ρ ≤ η/200. Draw k = ceil(Qn/ℓ)
independent uniform labels with replacement and sort them once.
Choose Q large enough that m = floor(Cn/ℓ) ≤ ηk and
exp((B/Q − 2η²)k) ≤ 1/100 for all sufficiently large n.
We may assume k ≤ n and a(d+1)k ≤ ρn. For bounded smaller n sort
everything and use the optimum, paying for H. The cap εn/10 on the free allowance pays for this fallback. It is
inactive for sufficiently large n.

### Why a successful sample transfers

For plan i let bᵢ count the most passing targets after setting aside
up to ρn keys, counting even targets set aside. Analyse its draws in
order, maintaining a used set initially empty. A draw is free if it
has a passing option ignoring the used keys. Otherwise, for a target
with options reserve one forbidden subset of surviving cheap keys
for **each** option and add their union to the used set. Each witness
needs at most d+1 keys by the size bound. Bundles at distinct draws
are disjoint, even when labels repeat. Non-targets and positions
without options are never selected.

The used set stays within ρn. Conditional on the past the probability
of a free draw is at most bᵢ/n. The bounded-difference Hoeffding
bound and a union bound give, except with probability 1/100,
simultaneously for all plans at most k(bᵢ/n + η) free draws.
For a fixed optimal plan and H the fraction of sampled passing
targets outside H is also within η from below of its population
fraction except with probability 1/100 for large n.

A state chooses one plan and selects some draw positions, naming
one option per selected position. Each selected position records an
acceptable subset of its cheap keys. The state may also ignore m
global keys. Let v count distinct keys that are cheaper than some
selected target requesting them and neither ignored nor recorded
at that position. Each selected nonfree position contributes one
distinct ignored or outstanding key, since its chosen option's
forbidden witness cannot fit in its record. Consequently

    selected/k ≤ bᵢ/n + η + (m+v)/k.

This holds for adaptively chosen states. No matching spread
assumption is needed, even for an isolated edge per target.

### Finding such a state

Try grid levels 0, η, 2η, ... up to 1. At level λ keep all initial
states with selected/k − |Aᵢ|/n ≥ λ. Records and ignored sets start
empty. Drop options rejecting the empty set. Give equal weights of
total one. Skip empty levels. At the level rounded down from
OPT/n − η (abstain if OPT ≤ 2η), the good sample supplies an initial
state using just the true passing draws and one passing option each.

Use the capacity menu update. Before each round save the normalised
distribution, then draw one fresh uniform key y. For each state take
the dearest selected target requesting y without recording it,
using minus infinity for none or ignored y. The sorted sample orders
all these thresholds. Take the shortest prefix in decreasing order
of mass at least τ, using this round's frozen masses. If y is cheaper
than the last threshold mark the prefix and repeat on the suffix.
Otherwise stop. Stop also when less than τ remains. The unmarked
positive mass is at most τ and the comparisons at most 1+R/τ for
marked mass R.

Replace each marked state by up to two children of one quarter its
weight each. Either ignore y globally or record y at the position
giving the threshold. Omit illegal children. The good path ignores
members of H and otherwise records. Heredity ensures legality and
there are at most m+dk updates along it. With

    P = Bn/ℓ + k ln(a+1) + (m+dk) ln 4

the total weight stays at least exp(−P), so ΣR ≤ 2P by the factor
1−R/2 per round. Use τ = ηk/(200n), T = ceil(400Pn/(ηk)) rounds
and cap comparisons at ceil(T+2P/τ), abandoning levels on overflow
or extinction. The good level survives. Its random state from a
uniformly chosen saved distribution has

    E v ≤ n(2P/T + τ) ≤ ηk/100,

since v/n is exactly the chance of a positive test before probing.
Thus except with probability 1/100 the returned plan there satisfies
bᵢ − |Aᵢ| ≥ OPT − 5ηn. The sort and all capped levels cost O(n).
One can round P upwards to an integer of order k.

### Recovering actual targets

Use fresh coins at each returned plan. Give each option its own
row slot with threshold x. Run the [fresh mask scan](MASK_COVER.md)
with j tickets per key and independent incidence probability
1/(2(d+1)). Use separate copies for row slots and keys with public
tie breaks. This returns K with E|K| ≤ an/j. For analysis fix a
witness set H' for bᵢ and a passing option at each of those targets.

If this option fails after removing K then some cheap surviving key
belongs to H', by heredity. Conditional on K an independent fresh
mask picks that key and avoids all at most d cheap keys outside H'
with probability at least 1/(4(d+1)). The local fresh mask inequality
therefore bounds expected misses by 4(d+1)(j+1)|H'|. To check all
options actually run d+1 rounds of [batched extrema](../batches/SPARSE_MAXIMA.md)
on the surviving proposals, removing the minimum locally each time.
This reveals the full cheap set or proves it too large. Drop targets
in K. The expected loss from bᵢ − |Aᵢ| is bounded above by expected
misses plus twice E|K|, at most ηn/100.

By Markov and the preceding bounds the best verified gain, including
abstention, is at least OPT − 6ηn with probability at least 0.96.
Repeat independently a constant number of times to bring failure
below η and keep the best. This proves the expectation claim.

[Lean](../../LinearMatroid/PaidMenu.lean) checks the witness escape,
disjoint bundle count, fresh missed-key implication, score transfer
and truncation arithmetic. Sampling, the algorithmic primitives,
minimax and the matroid reductions are written arguments.
