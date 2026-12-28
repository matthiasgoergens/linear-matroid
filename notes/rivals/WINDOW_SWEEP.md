# What all the comparisons together rule out

[Charging cycles across cutoffs](CYCLE_SWEEP.md) strengthens the bound
even when every compared pair has zero partner probability.

The [single-window bound](PIVOTAL_WINDOW.md) charged a matching of
frequent synthetic partners with bounded shifts. We can charge
**every known pair at once**, with arbitrary shifts, including when
the compatible basis is selected after seeing the synthetic scores.

Give each label i an independent score Sᵢ = Uᵢ−yᵢ, with Uᵢ uniform on
[0,1] and arbitrary fixed real yᵢ. Let B be the synthetic minimum
basis. Take any partial order P of real comparisons, with K(P) the
set of greedy bases of its linear extensions. For an unordered pair
i,j expose every score except those two. Inside the intersection of
their unit supports, consider the times t when i,j are parallel
nonloops after contracting the *other* labels with score below t.
This is an interval, possibly empty. Once parallel the pair remains
parallel until spanned, by diminishing returns. Write ℓᵢⱼ for its
length. Its mean is the [partner probability](PIVOTAL_GRAPH.md)
qᵢⱼ, by conditioning on Sⱼ.

**Sweep theorem.** Count every unordered comparable pair just once.
For the sum of scores S(H) of a basis H,

    E [min_{H in K(P)} S(H) − S(B)]
        ≥ (1/12) Σ_{i,j comparable} E ℓᵢⱼ³
        ≥ (1/12) Σ_{i,j comparable} qᵢⱼ³.                    (1)

P is fixed before the fresh draw. There is no disjointness
requirement, no factor for the range of the offsets, and no
division by n. For m disjoint pairs with q ≥ τ this pays mτ³/12,
compared with the earlier m²(τ/4)⁶/(16n).

## One sweep through a fixed cutoff

Fix the scores and a cutoff t. Call labels below t low and all
others high. Ignore the null set of ties. For every comparison
y before x in P mark it if

* Sₓ < t < Sᵧ, and
* the interval centred at t reaching the farther of Sₓ,Sᵧ is
  strictly inside the pivotal interval of x,y.

Write L for the low set. **Every** H in K(P) satisfies

    number of marks at t ≤ r(L) − |H ∩ L|.                    (2)

Start from any extension giving H. Peel labels in decreasing order
of distance from t. Within the surviving list, bubble a low label
to the front or a high label to the back by adjacent swaps. Freeze
it there and continue in the remaining middle list. Frozen low
labels precede that list and frozen high labels follow it.
The internal order of unpeeled labels is still their real order.

Track the number of low greedy winners. For a swap of consecutive
labels only those two greedy bits can change. Within one side their
sum stays fixed. Moving a low x ahead of a high y gains exactly

    r(A+x) + r(A+y) − r(A) − r(A+x+y) ≥ 0

for the prefix A before the pair. A marked pair must make this
swap when the first of its endpoints is peeled. Let b be that
endpoint's distance from t. The prefix A then contains every other
label below t−b and no label above t+b. Parallelism holds after
contracting the smaller prefix and neither label is spanned even
after contracting the larger prefix with the pair omitted. Hence
the displayed gain is one, regardless of which intervening labels
actually occur in A. This is the reason for using symmetric
windows. All marks are paid by different swaps. The final order
has L first and takes r(L) there, proving (2).

## Integrate the marks

For fixed other scores let the pair interval be (a,b). At any
t inside it put z = min(t−a,b−t). The required x score has an
interval of length z to the left and y has one of length z to
the right. The conditional probability of a mark is z², giving

    ∫ₐᵇ z² dt = 2 ∫₀^((b−a)/2) u² du = (b−a)³/12.

The integral of the right side of (2) is S(H)−S(B), since B
fills each prefix and both bases have equal size. The marks never
used the choice of extension. Minimise after the draw, average
and use Jensen for the final inequality of (1).

## Real information from a synthetic test

Now fix any prior on real input orders. Write G for its optimum,
μ for the law of G and p for its membership marginals. Use
[calibrated offsets](CALIBRATED.md), so B also has marginals p.
Distinguish two optimisation problems on couplings to iid uniforms U.

* C is the least E U(H) over bases H with marginals p. It is
  attained by B.
* A is the least E U(H) with the full law of H fixed to μ.

Write Δ = A−C ≥ 0. These are unshifted sums. Let T be any finite
real comparison transcript including private choices, P_T the
comparisons it establishes, and I(G;T) mutual information in nats.
Put W(T) = Σ E ℓᵢⱼ³/12 over all pairs ordered by P_T, using a fresh
synthetic draw for the coefficients. Then

    E W(T) ≤ Δ + √(n I(G;T)/2).                               (3)

In particular if μ is the synthetic answer law itself, comparing any
linear matching with q bounded below learns Ω(n) bits about G, even
when the real order law given its basis is completely adversarial.
The same holds when μ can be coupled to B with o(n) mean exchanges,
since such a coupling costs at most o(n) extra raw score.

**Proof.** Couple U to G at cost A (or within an arbitrarily small
error), then draw T from its conditional law given G. Thus U and T
are conditionally independent given G. For each t define

    f_t(U) = min_{H in K(P_t)} S(H).

Changing one uniform changes f_t by at most one. For fresh uniforms
the expectation is at least E S(B) + W(t) by (1). Under the actual
conditional law of U given T=t the expectation can drop by at most
√(n D_t/2), where D_t is its relative entropy from fresh uniforms.
Indeed the Doob martingale revealing independent coordinates has
conditional increment ranges of length at most one, so the centred
log moment generating function is at most nλ²/8 by Hoeffding's
lemma. Apply Jensen to the likelihood ratio to get the bound
D_t/λ + nλ/8 and minimise over λ > 0.

Under the coupling G belongs to K(P_T), so f_T(U) ≤ S(G).
Average over T, using E D_T = I(U;T) ≤ I(G;T) and concavity of
the square root. Both expected offset sums equal y·p, leaving
exactly A−C. This proves (3). In contrast to a claim about the
real weights being independent, only the **basis law** enters Δ.

### Consequence for the hard priors

On the [record sequence](HARD_SPLITS.md) every linear comparison
experiment has I(G;T) = o(n). Compare every pair with q ≥ τ for
any fixed τ > 0. This takes at most n/(2τ) comparisons by the row
sums. The remaining q cubes total at most nτ²/2. Sending τ to zero
after taking the limit gives

    Σ_{i<j} qᵢⱼ³ ≤ 12 Δ + o(n).

Consequently if Δ = o(n), [the calibrated dichotomy](CALIBRATED.md#a-stronger-test-than-the-rank-of-a-random-subset)
forces the synthetic thresholds to have total variance o(n).
In this case the **real answer law** can itself be coupled within
o(n) bits of independent Bernoulli(p) sampling. Indeed in the
coupling attaining A, set R = {i : Uᵢ < pᵢ}. Then

    E Σ_{i in G △ R} |Uᵢ−pᵢ|
      = A − Σᵢ pᵢ²/2 = Δ + (1/2) Σᵢ Var(Tᵢ),

where Tᵢ denotes the synthetic clipped threshold. This follows by
subtracting the equal mean prices p(G) and p(R). At most 2εn
labels in expectation are within ε of their cutoffs. Divide the
remaining bill by ε, then let ε decrease. Equivalently the entropy
of G is within o(n) bits of Σ H₂(pᵢ), by coding the disagreement
mask. Conversely an o(n) entropy deficit implies an o(n) Hamming
coupling by revealing the bits successively, using the same fresh
uniform for each conditional and marginal probability and applying
Pinsker and Cauchy–Schwarz to the chain rule.

Thus on any subsequence where the real winner law has a linear
entropy deficit, the extra coupling cost Δ must be linear too.
The open difficulty is to use that cost when the true winner law
has dependencies, or to exploit nearly independent winner bits
without assuming independent keys. The bound (1) is relative to
the empty transcript and cannot simply be charged anew after every
observation.

[Guessing outside winners](CONTEXT_TRANSFER.md) tests this
near-independence case. A single projected solve with low
conditional information leakage suffices for a two-way split.

## Checks

[WindowSweep.lean](../../LinearMatroid/WindowSweep.lean) proves persistence
at intermediate prefixes from the rank axioms, the gain of an
adjacent swap, the sum over a legal sweep, the cubic tangent and
the cost cancellation. Constructing the sweep, its probability
integral and information arguments are written proofs.
[Exact enumeration](../../scripts/check_window_sweep.py) tests integrated marks
against the least compatible score gap on five four-label rank
tables, three shift patterns and all 24 assignments of distinct
grid residuals, for every consistent subset of pair answers.
Of 195,480 tests, 57,892 have positive charges.
