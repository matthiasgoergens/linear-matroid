# Hiding disagreement partners even from the full orders

[A binary example](STAR_PARTNERS.md) refutes the proposed universal entropy bound and gives a sharp limit on rare membership changes.

A tester sees the entire first weight order P. Another sees the
entire second order Q. They know the joint law, may agree on their
strategies and may compute the exact bases for free. How many of
the comparisons witnessing different winners can they **both**
name on short lists?

For any prior on any matroid, expected linear comparisons can make
the number arbitrarily small compared with n, for one prescribed
matching rule. The same learner works against all such lists at
once. This trades the one-sided access in [adaptive packing](../trees/ADAPTIVE_PACKING.md)
for unrestricted information at each end. Neither tester gets the
learner's private coins or transcript. The theorem also works for
disagreement witnesses that are not a matching.

## The operator bound

Use any finite prior π on strict orders, deleting zero probabilities.
Give each index e a comparison. Repeated comparisons are allowed.
Fix nonnegative numbers Jₑ(p,q), zero when the orders agree on that
comparison, with

    Σₑ Jₑ(p,q)² ≤ B    for every p,q.

For example J can indicate the edges of the [symmetric inversion
matching](INVERSION_MATCH.md) with B = n/2. It need not be symmetric.
Fix the whole rule before constructing the learner.

**Theorem.** For any budget M > 0 there is a randomised comparison
tree of prior expected cost at most M. Record the tree choice and
the path in T. Draw Q independently from the posterior given T,
keeping P as the original input. For **every** pair of real arrays
fₑ(p), gₑ(q),

    |E Σₑ Jₑ(P,Q) fₑ(P) gₑ(Q)|
       ≤ √(B/M) · √(E Σₑ fₑ(P)²) · √(E Σₑ gₑ(Q)²).            (1)

Equivalently, for K(p,q) = Pr[Q=q | P=p], each matrix with entries
K(p,q) Jₑ(p,q) has operator norm at most √(B/M) on L²(π).
The array version follows by Cauchy–Schwarz over indices, and
testing one index gives the converse. We bound the norm of each
masked operator, not the sum of their norms.

### Proof

Take nonnegative tests with both squared norms one. Absolute values
and scaling suffice. Consider a finite mixture of these tests,
with hidden mixture index Z independent of the orders. Put

    aₑ(p) = E_Z fₑ(p)²,     bₑ(q) = E_Z gₑ(q)²,
    cₑ(p,q) = E_Z fₑ(p) gₑ(q).

By Cauchy–Schwarz, cₑ² ≤ aₑ bₑ. In particular mixing tests does
not require knowing Z when choosing the comparisons.

At each node of the tree query any still unasked index with
posterior mean aₑ above 1/M. Skip any comparison of known outcome.
Charge aₑ(P) to the actual order. No index is charged twice,
so all charges together have expectation at most one. Conditional
expectation at each node now bounds expected comparisons by M.

At a leaf all comparisons whose outcomes are known have Jₑ = 0.
On every remaining comparison, the two leaf draws are independent,
so the conditional expectation of aₑ(P)bₑ(Q) is at most the
conditional mean of bₑ(Q) divided by M. Sum and average over
leaves. The marginal of Q is still π, giving

    E Σ_{e still unknown} cₑ(P,Q)² ≤ 1/M.

Cauchy–Schwarz against J gives the desired bound for the mixture.
Equivalently, for any real t the expected mixed score S satisfies
2tS ≤ t² B + 1/M, the form used in Lean.

For each finite test set, finite minimax now gives one mixture of
admissible deterministic trees satisfying every test in the set.
There are only finitely many trees without repeated comparisons.
Recording the tree choice makes the payoff linear in the tree
mixture, despite the posterior draw. Compactness of this simplex
gives one learner for all tests by the finite intersection property.

## What the tester may know

For 0/1 masks, take the arrays to be indicators of private lists
of expected sizes L and R. The expected number of designated
comparisons named on both lists is at most √(BLR/M). Lists may
depend on **all** of their own order, and their sizes can be
concentrated on rare events. Shared independent randomness also
works by averaging and Cauchy–Schwarz. In particular B ≤ n and
L,R ≤ dn give at most εn hits for M = d²n/ε².

Unlike a [pair of input-dependent price lists](POSTERIOR_ROWS.md),
the private lists here can be chosen **after seeing the coupling**.
The cost of that freedom is the fixed witness rule. The theorem
does not let either tester see which specific other order was
drawn. It does not bound the probability that just one list hits.

## A conditional entropy obstruction on arbitrary matroids

Here is a witness depending only on the two answers. For every
label x whose membership differs, take the first y in public ID
order exchangeable with x simultaneously in both bases. Such y
exists. In the basis containing x, the span of the other members
excludes x. The fundamental circuit of x in the other basis must
therefore contain another label outside that span. This label
works in both directions. The two optima force opposite comparisons.

Write Lₓ = y, or a blank if membership agrees. Use directed indices
(x,y) so that repeated use of y causes no conflict. Let J indicate
these choices. This is a symmetric rule in the two inputs, B = n
suffices and m = E Σ Jₑ equals twice the expected number of misses.

Write aₑ(p) = Pr[Lₓ=y | P=p]. By symmetry of posterior resampling
the conditional probabilities at Q are the same functions. Take
fₑ = gₑ = √aₑ in (1). Both squared norms equal m, so

    E Σ Jₑ √(aₑ(P) aₑ(Q)) ≤ m √(n/M).

For m > 0 give each triple (p,q,e) probability proportional to
its joint input probability times Jₑ(p,q). Jensen's inequality
for −log₂ and symmetry give

    Σₓ H(Lₓ | P) ≥ E Σₑ Jₑ log₂(1/aₑ(P)) ≥ (m/2) log₂(M/n).   (2)

The omitted entropy terms for blanks are nonnegative. Meanwhile

    H((Lₓ)ₓ | P) ≤ H(G(Q) | P) ≤ n,

since the witness vector is computed from the two bases. Thus
the sum of individual uncertainties can be forced far above their
joint uncertainty even conditional on the **whole first order**.

If expected linear comparisons fail, use [hard record priors](../rivals/HARD_SPLITS.md)
with unbounded rate R and membership variance at least δn.
[Variance accounting](EXCHANGE_PACKING.md#consequence-for-the-main-conjecture)
bounds expected variance loss by M/R. Take M = δnR/2, giving
m ≥ δn and hence Ω(n log R) on the left of (2). This is conditional
on failure of linearity. It does not construct a hard prior.

## A sufficient condition for the original problem

It would suffice to show that for every prior we can choose a
symmetric deterministic witness rule as above such that under
**every** posterior coupling with m ≥ n/24 the sum of conditional
partner entropies given P is at most Cn, for an absolute C.
Indeed take M/n > 2^(48C) in (2). There must be a coupling
with m < n/24. Predict the optimum of its posterior draw.
Finite minimax on misses plus n/(48M) times comparisons gives
worst-input expected misses at most n/24 and linear expected
cost. [Thinned repair](../repair/THINNED_SQUARE.md) finishes with
fresh predictions on minors. Equivalently the conditional hard
record argument rules out such a uniform entropy bound if
linearity fails. [Star partners](STAR_PARTNERS.md) disprove this sufficient condition
for the stated symmetric exchanges. Even the empty transcript can
give superlinear marginal entropy when every partner is forced.
The more restricted hard record conclusion above is unaffected.

## Formal scope

[PrivateSpectral.lean](../../LinearMatroid/PrivateSpectral.lean)
proves the rational mixture moment bound, independent product
factorisation, linearised score estimate and tree accounting for
supplied charges and leaf moments. At a leaf multiply the right
moment, squared mask and mixed payoff by its probability, leaving
the left moment conditional. The construction of this ledger,
minimax, entropy argument and matroid applications are written proofs.
