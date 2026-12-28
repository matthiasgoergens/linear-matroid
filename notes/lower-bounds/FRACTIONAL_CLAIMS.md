# Short proofs on just one side

[One-sided short proofs after any transcript](MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

**Update.** [Deleting upsets](CONE_DELETION.md) bounds the number
of escaping losers using only the incidence of chains in downsets.

A comparison can put an entire downset below a target. Instead of
counting how many such downsets certify a loss, we can ask how well
a random one contradicts proposed wins. **Only the win side needs
a short description.** There is no need to encode any of the
distributions witnessing losses.

## A concrete preparation target

Use a strict order, minimise, and let P be any transcript of m comparisons
on n ≥ 1 labels. Write z ≤ₚ y for reachability, including equality.
Handle fixed answers directly. At each live x list all feasible win
claims U of length at most d, for a fixed positive d. A claim guarantees
a win if all its labels are dearer than x. This includes all short
comparison proofs by [redirection](REDIRECT.md). We may also use any
subfamily selected from P.

Count two quantities on the actual input.

* g counts winners with a satisfied listed claim, including known winners.
* b counts losers for which the following linear program is infeasible,
  omitting known losers. For a fixed integer k ≥ 1, put a probability
  distribution on labels y actually cheaper than x, such that for
  **each** listed U,

      Pr[there is a z in U with z ≤ₚ y] ≥ 1/k.

  With no listed claims the condition is automatic.

**Theorem.** For any fixed ε > 0, in expected
O_{d,k,ε}(n log₂(2+m/n)) further comparisons on each order we can
output W missing at most εn of those g winners and containing at most
b losers. The algorithm knows neither g nor b. It does not test LP
feasibility on the actual order. In particular if b = 0 there are
no false positives, even if most winners have no short proof.

Thus it suffices on every required two-basis instance to prepare P
in expected linear comparisons and have

    E[g − 96b] ≥ δn

for an absolute δ > 0. Take ε = δ/2 and apply [noisy partial
answers](../certificates/NOISY.md), since |W| − 96|W − G| ≥ g − εn − 96b.
One may reverse the order and dualise. The construction of such
preparations for arbitrary matroids remains open.

Any actual loss proof of length at most k gives a feasible distribution.
Redirect it to cheaper endpoints and sample uniformly. Every win
claim conflicts with some endpoint by reachability. But it suffices
to hit the **listed** win claims fractionally. For example if every
loser has such a short proof we only need a positive fraction of
short wins, however long the other win proofs are.

## Why only one side pays for a description

Record for each target its cheapest satisfied win claim, or a blank
if none is satisfied. Minimise the sum of powers of two with the
cheapest key getting the largest power, so on nonblanks this minimises
over all listed claims. With distinct labels in each claim the
[histogram argument](CHAIN_CLAIMS.md#how-to-count-the-possibilities)
bounds the number of records by

    N ≤ 2ⁿ binom(n+dn,n).

Use all records from extensions of P. In particular the actual
record is present. Blanks include **both** uncovered winners and
losers. Start with unit weights. At target x do the following.

1. If at most ρ = 2^(−a) of the weight is nonblank here, omit x
   from W, multiply the weights of the blank records by ρ, and move on.
2. Otherwise sample a nonblank record by weight and a uniform
   endpoint z of its claim, giving a distribution μ. Call y heavy if
   μ{z : z ≤ₚ y} ≥ α = 1/(dk).
3. Use the reversed [path sweep](PATH_HALVING.md#what-the-search-needs)
   with threshold α. It asks at most 8/α comparisons with x.
   On a pass all heavy y are dearer than x. Put x in W and move on.
   On a failure a nominee at or below x has at least α/4 of the
   endpoint mass known at or below it. Discard all records thereby
   contradicted and retry this target. Equality to x is free to test.

In step 3 a failure removes at least ρα/4 of total record weight.
The actual record cannot be removed. On a loser with a feasible LP,
sample y independently from its distribution. For every claim in
the pool, the probability of z ≤ₚ y is at least 1/(dk), since a
hit contains at least one of at most d endpoints. Averaging over
the pool gives a **cheap heavy y**, excluding a pass. This proves
the false positive bound.

With s omissions, t of them actual blanks, and f failures,

    ρᵗ ≤ N (2ρ)ˢ (1−ρα/4)ᶠ.

Hence (a−1)(s−t) ≤ log₂ N + t. Choose a constant integer a ≥ 2
large enough that s−t ≤ εn. Also f = O_{d,k,ε}(n).
This proves the recall and cost bounds, including a single shared
path preparation. No independence assumption on the hidden order
was used.

## Long claims on both sides

More generally supply a known menu of at most exp(Cn) records. Each
entry is blank or a distribution on keys claimed to be dearer than x.
On the actual order require one record whose nonblank entries are
supported entirely on dearer keys and cover g winners. For each
loser except b allow a distribution on cheaper keys y such that
for **every** nonblank entry ν at this target,

    Pr[z ≤ₚ y] ≥ α,    z drawn from ν independently of y.

The same conclusion holds for constant α > 0 and C. Simply mix the
entry distributions in step 2. A false claim at even one support
point still invalidates the whole record. No length bound is needed.
For example one may index records by bases B. At x in B one may use
any distribution on its fundamental cocircuit minus x, or keys
known above those labels. At the true basis all those assertions
hold. Obtaining enough conflict with actual losses is the hard part.

### A graphic separation

Fix l ≥ 2. Index rows and columns separately by the l-subsets of
{1,…,2l}. Form internally disjoint paths between two vertices, one
path per row A, with one edge e(A,B) per column B in series. Add a
direct edge x between the terminals. Add bridge edges z_i, u_A, v_B and y_j
on fresh leaves. The known comparisons are just

    z_i < u_A for i in A,    u_A < e(A,B) < v_B,    v_B < y_j for j in B.

Every z_i is below every y_j by transitivity. With r rows
there are only 2r² + 2lr comparisons for at least r² edges.

Consider two promised cases, all z above x or all y below x.
In the first case x wins because no path precedes it. In the second
it loses because every path does. One win entry uniform on the z's
and one loss distribution uniform on the y's have conflict probability
one. In fact comparing x to one z distinguishes the promised cases.

Yet certifying **either answer against all extensions of P** takes
at least l+1 new comparisons. By redirection, a win proof must put
an upset above x meeting every row. Each z_i covers the rows
containing i, each u_A or path edge covers only its row,
and v_B and y_j cover none. At most l choices cannot cover all rows. Replace
each single-row choice by any index in that row, then choose a row
avoiding the chosen indices. Dually a loss proof needs a downset
containing an entire row. At most l choices leave a column untouched
by the same argument. Conversely l+1 distinct indices suffice on
either promised side. This separation concerns one target, not a
hard family for optimisation.

## Formal scope

[FractionalClaims.lean](../../LinearMatroid/FractionalClaims.lean) proves
the double counting for arbitrary rational distributions represented
by repetitions, including the conversion from hits on variable-length
claims to heavy endpoints, and the score inequality. For the uniform
endpoint experiment replicate each row inversely to its length
before applying the variable-length lemma with the original d.
The menu algorithm, application of the path sweep, reduction and
graphic example above are mathematical arguments.

## A less demanding test using priors

There is a way to dispense with the factor 96 entirely. Allow the
preparation and the choice of claim families to depend on the input
prior. For each label let p be its **initial** win probability and set

* a = probability of a covered win conditional on winning,
* c = probability of feasible fractional blocking conditional on losing.

Include all preparation randomness and use arbitrary values in [0,1]
for null conditioning events. Include fixed answers as successful.
The following sum is sufficient if it is at least δn for some absolute
δ > 0 under every prior with membership variance above n/192, using
expected O(n) preparation comparisons and constant d,k:

    ∑ₓ pₓ(1−pₓ) (aₓ + cₓ − 1).

Indeed, write tp and fp for the probabilities of a true and false
positive at one label, and s for the probability of skipping a covered
win there. Then tp ≥ pa − s and fp ≤ (1−p)(1−c), so

    tp − p(tp+fp) ≥ p(1−p)(a+c−1) − s.

Summing costs at most εn in skips. With ε = δ/2 the set W has
linear expected advantage over initial marginals. Apply the
[posterior score argument](../prediction/POSTERIOR.md#how-to-witness-progress-without-computing-the-posterior).
This criterion applies to all matroids directly. For example when
p = 1/2 throughout, 10% coverage of wins and 91% blocking of losses
suffice. These are conditional rates, so they need not hold
simultaneously on any individual order.

### A necessary obstruction on hard priors

On the [hard sequence](../rivals/HARD_SPLITS.md) for a hypothetical negative
answer, the sum of **positive parts** of these terms is o(n) for
every such preparation. Indeed, suppress labels with negative terms
by ignoring their predictions. Linear advantage on any subsequence
would give linear squared movement there. Take ε arbitrarily small
but fixed before passing to the limit. This works even if each
label separately chooses its best rule for selecting a subfamily
from the transcript, as long as d,k stay fixed. The
comparisons needed to prepare the transcript must be shared.

What must happen on the losing orders that escape? Finite minimax
applied to the incidence matrix of cheap keys against listed claims
gives an equivalent description of LP failure. There exists a
distribution on the listed win claims such that **every** actual
cheap key y satisfies

    Pr[U contains a z ≤ₚ y] < 1/k.

Each U must have some cheap endpoint since x loses. In particular
one can choose at least ⌈k/d⌉ claims with pairwise disjoint nonempty
sets of cheap endpoints. After j choices the probability of touching
any of their at most jd cheap endpoints is at most jd/k by reflexivity
and the union bound. This does not imply disjoint upsets.

Thus if short wins are common, a hard prior must supply comparably
frequent losses with this diffuse family of counterexamples, even
after pruning the win claims. More precisely the sum of
p(1−p) times the positive part of the difference between conditional
win coverage and conditional LP failure tends to zero after division
by n. [Lean](../../LinearMatroid/FractionalClaims.lean) checks the
single-label advantage inequality. The probabilistic implications
and minimax argument are written proofs.

[Successor-set packing](CONE_PACKING.md#unions-of-d-cones) gives a sufficient condition for the blocker LP after shared comparisons.
