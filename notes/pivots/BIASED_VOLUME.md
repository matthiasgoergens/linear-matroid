# One bit per label buys arbitrary hidden sampling rates

[Volume forecasts](VOLUME_FORECAST.md) let exponentially rare masks
pay for many predictions. We can choose the sampling rates after
seeing the entire order, to arbitrary precision. The comparison tree
never receives these rates.

Fix a dyadic constant 0 < δ < 1/2. For each label i choose any
p_i in [δ,1−δ]. In a price interval I contract earlier labels and
restrict to I. Put

    k_p(I) = −log₂ E_p 2^(−distance(S, bases of I)),

where S uses independent coins of the indicated rates and distance
counts label disagreements. On the balanced binary tree of price
slots padded on the right to a power of two, one deterministic
comparison tree sorts every input in

    O_δ(n + min_p Σ_{nonroot I} k_p(I))                         (1)

comparisons. The same p is used at all depths here. The minimum
can depend on the input. Compilation is unrestricted.

In particular we can use any law ν_I supported on bases of each
slice. Write v_i for its marginal at i in that slice. Each summand
is at most

    [Σ_{i in I} H₂(v_i) − H(ν_I)] + Σ_{i in I} KL₂(v_i || p_i).

These are the dependence within a basis and the cost of changing
individual rates. Indeed the sum is relative entropy against the
product law, which bounds the surprise of the basis event. This
gives a sufficient condition for linear cost using possibly
correlated bases in every interval. Even the basis laws need never
be computed.

## Rounding arbitrarily many real parameters

Independently round p_i to Q_i in {δ,1−δ} with mean p_i. For any
nonnegative finite cost D on bit strings let K(p) = −log₂ E_p 2^(−D).
We claim

    E_Q K(Q) ≤ C_δ K(p).                                       (2)

The useful feature is the absence of any additive cost. Rounding
every rate to the nearest endpoint could give a large systematic
rank error.

For any product law P of full support,

    K(P) = min_ν [ E_ν D + KL₂(ν || P) ].

Indeed subtracting K(P) from the bracket gives divergence to the
law proportional to P times 2^(−D). Take the minimiser ν for p.

Draw Q independently across coordinates. Generate a string in
public coordinate order. Given the previous bits let v be ν's
conditional probability of a one. With p,q denoting the current
original and rounded rates, use conditional probability

    u = q v/p                         if v ≤ p,
    u = 1 − (1−q)(1−v)/(1−p)          otherwise.

The current Q_i is independent of the previous bits. Averaging u
gives v, so the string has law ν. Conditional on the entire Q call
its law ν_Q. Conditioning on future rates leaves each step unchanged.

We have |u−q| ≤ |v−p|/δ. The elementary inequalities in natural
log units are

    2(v−p)² ≤ KL(v || p),       KL(u || q) ≤ (u−q)²/[q(1−q)].

The first follows by second derivative at least four in v, the
second by log z ≤ z−1. Hence the conditional divergence against q
is at most C_δ times that against p, with C_δ = 1/[2δ³(1−δ)].
By the chain rule the expected KL₂(ν_Q || product(Q)) satisfies
the same comparison. The average cost D is unchanged. Testing ν_Q
in the variational formula proves (2).

Apply (2) to every slice with the **same rounding**. By averaging,
one n-bit endpoint vector works for the entire sum.

## Comparison compilation

Mix all endpoint vectors uniformly, at cost n bits of negative
log mass. For a fixed vector run the [phase decoder](VOLUME_FORECAST.md#a-public-decoder-and-a-backwards-probability-calculation)
with independent mask bits of those rates. Here are all changes
to its backwards argument.

* With w wrong forecasts the conditional mean Z of the exponential
  weight is at most (1−δ/2)^w. Each miss prescribes one bit and
  its violation has probability at least δ.
* In a phase a ≤ t < 2a, choose the greatest depth d satisfying
  K_d+1 ≤ a log₂(1/(1−δ/2))/4, where K_d sums the rounded costs
  at depth d. Use zero if there is none. The initial event
  Z ≥ 2^(−K_d−1) still has probability at least 2^(−K_d−1).
  On this event at most a/4 forecasts miss. The next mask bit
  keeps Z from decreasing with probability at least δ, since
  one of the two children reaches their weighted average.
* The negative log cost of all successful phases is O_δ(n).
  A suffix bit at level j is only paid in phases with
  a < 4(K_j+1)/log₂(1/(1−δ/2)). Indeed otherwise depth j itself
  qualified. The geometric sum gives O_δ(K_j+1) such steps.

Weighted insertion now gives (1). For n ≤ 1 no comparisons are
needed. The same calculation with L levels gives a code for
ordered buckets. For fixed equal bucket sizes with possible short
last bucket use the expected comparison extraction from the phase
decoder note, and solve the interval minors separately.

## Allowing the rates to drift

Let L ≥ 1 be the number of encoded levels, at most ceil(log₂ n).
Choose rates p_{i,d} separately at every level. Put

    V = Σ_i Σ_{d=2}^L |p_{i,d} − p_{i,d−1}| / (1−2δ),
    N = n(L−1).

We can replace the sum in (1) by the level-specific sum plus

    V log₂(eN/V),

taken as zero at V = 0. Use one independent uniform number per
label for rounding at every depth, rounding high if the number
is below (p_{i,d}−δ)/(1−2δ). At each depth the rounding lemma
still applies. The expected number of changes is V. Encode the
first vector, the number b of changes in fixed width, and the
index of the changed positions among the binomial(N,b) choices.
The expected extra cost is O(n) plus the displayed term by
concavity. One table has at most the average combined bill.

The decoder also guesses one depth per phase uniformly from
0 through L, costing O(log(n+1) log(L+1)) = O(n) bits altogether.
This lets it draw that phase's mask from the appropriate row.
The suffix argument above never used monotonicity of the costs.
Depth zero needs no mask. Thus even this larger menu is public.

## Certify memberships while ignoring most labels

Fix constants α > 0 and B. Suppose some subset A of at least αn
labels admits a minor on A whose biased volume sum in the induced
order is at most Bn. The minor can be formed by contracting and
deleting the other labels in **any** way. There is no agreement
requirement between its optimum and the original optimum.

In expected O_{α,B,δ}(n) comparisons we can certify at least αn/4
original membership bits and leave one ordinary minor for the rest.
Neither A nor the contractions nor the rates are supplied.

Indeed, for each of at most 3^n choices of the minor, enumerate
the leaves of its sorting tree up to the linear depth guaranteed
by (1). This gives an exp(O_{B,δ}(n)) menu of ordered subsequences.
One is the true order of A. Apply the
[hidden chain algorithm](../lower-bounds/HIDDEN_CHAIN.md) with
ε = α/4. With probability at least half the certified chain covers
at least αn/2 members of A, by Markov. Repeat until its observable
length reaches αn/2. Apply the
[chain sandwich](../entropy/CHAIN_SANDWICH.md) in the **original**
matroid with b = ceil(12/α). At most αn/4 chain labels remain
ambiguous. The certificates are valid even if the chain found
belongs to an entirely different minor.

Thus existence of such a projection on every input in a minor-closed
class would imply expected linear optimisation there by geometric
shrinkage. Correctness of each certificate is unconditional. The
expected stopping time uses the promise.

## When the bias matters

Take the prefix quotas floor(i/3) in the true order. In a length-m
slice of rank r the fair cost is Ω(m) for large m. Indeed
D ≥ |S|−r, so E 2^(−D) ≤ 2^r (3/4)^m and r ≤ m/3+1.
Thus the fair sum is Θ(n log n). With p_i = 1/3 and δ = 1/4,
the [rotation argument](VOLUME_FORECAST.md#a-separation-on-nested-quotas)
gives at least binom(m−2,r−2)/(m−2) bases for large m.
Each has probability (1/3)^r (2/3)^(m−r). Their combined mass
is inverse polynomial in m since r = m/3 + O(1). Hence the new
sum is linear. This separates the estimates only.

Unrestricted optimisation still needs a way to handle persistent
local dependencies. Even for consecutive parallel pairs, every
intact pair has probability at least 2δ² of drawing zero or two
members, so all balanced levels above the pairs can remain expensive.
The optimum there takes just one comparison per pair.

[BiasedForecast.lean](../../LinearMatroid/BiasedForecast.lean) checks
the integer thinning and displacement calculations (complement for
the upper branch), and the weighted sum bound for prescribed bits
at unequal rates. The entropy argument, decoder analysis and
comparison conversion are written proofs.
