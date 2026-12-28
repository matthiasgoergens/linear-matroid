# How long a list of exchange partners is necessary?

There is a choice of hard distribution on which competition must
spread. In [Noisy probes](NOISY_PROBES.md) a frequently competing
pair could survive if detecting the exchange needed many membership
probes. Here we exclude such pairs outright, at the cost of weakening
the guarantee for individual guesses.

Let R = R(N) be the worst optimal Las Vegas comparison cost per label
through size N. If R grows without bound, there are instances of
sizes n ≤ N and priors on orders with the following properties, for
all sufficiently large R. Use strict orders and minimum bases. Draw
G,H independently from the optimum law.

* A linear number of labels have membership probabilities between
  0.08 and 0.92.
* Fix **any** x and a public shortlist D of possible partners. The
  chance that x belongs to G but not H and can be exchanged with
  some y in D in both bases is at most

      O(|D| / (R log₂ R)).                                      (1)

  In particular, for each of the uncertain labels above, capturing
  even half of the conditional probability given x in G but not H
  needs Ω(R log₂ R) names. This includes random lists independent
  of the two draws, charging expected length. A list chosen after
  seeing one basis is a different question.
* For **any** fixed m-label set S, tell a decoder just the winners
  outside S. The residual uncertainty satisfies

      H(G ∩ S | G − S) ≤ O(m log₂(2m) / R).                     (2)

  In fact the decoder only needs to know the induced matroid on S.
  Thus for m log(2m) = o(R), the most likely completion succeeds
  with probability 1−o(1). For log(2m) = o(R), a list of 2^o(m)
  completions succeeds with probability 1−o(1). These are separate
  guarantees for every S, with no union bound over sets.

The two statements use opposite information regimes. The shortlist
has no sample-dependent advice. The completion decoder effectively
gets almost a whole candidate basis. Neither statement says how to
find a good candidate from comparisons.

## Charge the unmodified answer entropy

Use the [local record construction](LOCAL_RECORD.md#put-a-price-directly-on-errors-and-comparisons)
with d = 0.1735, μ = 0.00025, replacing its objective by

    (V − μ(W + H(G))) / n.

As there, V prices one membership error at one and a comparison at
a, and W is the sum of membership variances. Choose a so that the
maximum is d. The same price calibration works because
d + 5μ/4 < 0.174, so 1/a = Θ(R). A comparison-free majority mask
shows Σ min(pᵢ,1−pᵢ) ≥ dn. Hence at least (d−0.08)n/0.42 labels
satisfy the stated marginal bounds.

For every experiment with transcript T including the independent
coins and expected comparison cost c, using the same instance again
at the posterior gives

    I(G;T) ≤ b c,            b = a/μ = Θ(1/R).                 (3)

Indeed the parent value is at most ac plus the expected posterior
value. Apply the record ceiling at each posterior, then cancel dn
and use concavity of W. This is the raw information argument from
[Hard splits](../rivals/HARD_SPLITS.md) with the local price.

For precision, in the single-child [compression inequality](LOCAL_RECORD.md#charge-a-compression)
write J for the mask of discrepancies between the kept bits and
the exact auxiliary answer after decoding. In that notation,

    d E k + g + μ(B+U+I(G;T))
      ≤ ac + E[e+(1+μ)s] + μ H(J|T).                           (4)

The decoded child answer is determined by G,T,J. This proves the
entropy part by the chain rule. The other terms follow exactly as
for the variance record. For an empty child use zero potential.
Thus exact fixings, nullity bounds from exact rejections and the
girth bounds survive. A single spill at an unknown location can
cost log₂ n additional bits. We do not assert the previous
single-label lower bound for every label.

## One binary question and two independent exchanges

For fixed x,y let u be the probability G contains x, omits y and
permits exchanging x for y. Let v be the reverse probability. Name
the directions so the comparison required by the first event is
rarer, of probability q ≤ 1/2. From (3) for this comparison,

    u log₂(1/q) + v log₂(1/(1−q)) ≤ b.                         (5)

Indeed mutual information is the average relative entropy of the
comparison outcome given G against its unconditional law. Each
exchange forces its own outcome, and all other terms are nonnegative.
If q = 0 the product uv vanishes.

For b ≤ 1/16 take t = √b and L = log₂(1/t). If q ≤ t, then uL ≤ b.
Otherwise u ≤ b and vq ≤ b by (5), and bL ≤ t since log₂ z ≤ z
for z ≥ 4. Hence in both cases

    uv ≤ b/L = 2b/log₂(1/b).

The product is precisely the probability of a symmetric exchange
in the specified orientation on two independent draws, even if
we interchanged the names in the calculation. Sum over D for (1).
There is always a partner if x belongs to G but not H. The circuit
of x in H must contain a y other than x outside the closure of
G minus x, or it would span x inside that closure. Such y works
in both directions.

One application to a public graph of candidate pairs is worth
making explicit. Counting both orientations, its expected number
of symmetric exchange edges is O(|edges|/(R log₂ R)). Even allowing
unbounded degrees, **no linear-size public graph covers a constant
fraction of the disagreements on average** when R diverges. This
statement concerns symmetric exchanges between two random optima,
not the comparisons needed to optimise. A comparison may be useful
without being such an edge.

## A group of hidden labels

Let C = G − S and let D be the matroid on S obtained by contracting
C and deleting the other exterior labels. Both D and G ∩ S are
functions of G. By optimality the latter is the greedy answer on
D for the restricted order. If T sorts just S, then

    H(G ∩ S | D) = I(G ∩ S ; T | D) ≤ I(G;T).

In particular no assumption about independence of the exterior
and the local order is needed. Apply (3) to merge sort for (2).
The same proof works with any experiment that supplies enough
information to decode together with D. For example a star of m−1
comparisons suffices for any one specified membership bit inside S,
since the rank test only uses its cheaper neighbours in S.

For the list claim, let h be the bound in (2). The realised
conditional surprise has mean at most h. Keeping completions of
surprise at most √(mh) needs at most 2^√(mh) slots per context
and fails with probability at most √(h/m) by Markov. At h = 0
the answer is determined. For one guess, conditional surprise is
at least one on every error of a most likely guess.

[Lean](../../LinearMatroid/OutsideAnswer.lean) proves the local
rank decoder and its dependence only on the cheaper set, the
product estimate from the scalar bounds of (5), and the finite sum
bound. The extremal prior, information inequalities and symmetric
exchange argument here are written proofs.
