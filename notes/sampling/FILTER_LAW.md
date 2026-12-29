# Karger filtering has an exact order-independent distribution

[A constant list of samples](FILTER_PORTFOLIO.md) works for every order and minor with additive error in the original ground size.

[Mixed sampling](MIXED_FIBRES.md) replaces the Boolean interval below
by independent sets of a bipartite graph.

[Adaptive sample reports](FILTER_PADDING.md) can still hide an entire
arbitrary minor even when every small augmentation is returned.

Fix a matroid of rank r on n labels and any strict cheap-first order.
For a sample S, reject x when the cheaper labels of S span x. Let D
be the number of rejections **including those inside S**. Thus the
Karger survivor count is n−D. Only comparisons cost anything.

Write N(j,h) for the number of sets of rank j and size j+h. We can
compute this table before seeing prices. Call h the nullity.

**Exact law.** For a uniform sample of rank j and nullity h, the
distribution of D depends only on N. In particular

    E[D] = h + (h+1) N(j,h+1) / N(j,h).

Use nonempty strata only, with out-of-range counts set to zero.
This holds in each restriction and contraction, in any fixed order.
It also gives the full law under any mixture of strata, including
independent sampling at a common rate p. The law concerns counts.
The identities of the rejected labels depend on the order.

## Count the fibres of sampled greedy

Let I be any independent set of size j. Write D(I) for both the
rejection set when sampling I and its cardinality when used as a
number. The samples giving greedy answer I are exactly

    I ∪ T,     T ⊆ D(I).

Indeed a sampled loser contributes nothing to the span at any later
step. Conversely adding any subset of the rejected labels keeps the
same greedy decisions on I, rejecting every addition. The entire
rejection set is unchanged throughout this interval.

Let a(j,d) count independent j-sets with d rejections. Then

    N(j,h) = Σ_{d≥h} binom(d,h) a(j,d).

The triangular system has unit diagonal. Start at h = n−j and
work down. It determines a without prices. Equivalently

    Σ_d a(j,d) z^d = Σ_h N(j,h) (z−1)^h.

For j = r this counts external activity of bases, taking the
greatest label in a circuit as active. The argument uses only the
rank-size counts behind the Tutte polynomial.

Exactly binom(d,h) a(j,d) samples in stratum (j,h) have D = d.
Multiply by d−h and sum to obtain the formula above. More generally

    E[binom(D−h,t)] = binom(h+t,t) N(j,h+t) / N(j,h).

For independent sampling, weighting each such sample by
p^(j+h) (1−p)^(n−j−h) gives the joint law of size, rank and D.
Its mean recovers [the usual identity](SAMPLE_CUT.md),
E[n−D] = E[rank(S)]/p, which sharpens r/p. Even conditional tails
can now be calculated without a weight comparison.

## Buying progress with nullity

Sample a **uniform basis** by free unweighted search. Its optimum
is already known, so no recursive solve is needed. Test every
outsider against the maximum in its fundamental support, treating
loops separately. One [batch](../../THEORY.md#verification-and-sampling)
takes expected O(n) comparisons. The expected number certified out is

    N(r,1) / N(r,0)
      = E_B Σ_{x outside B} 1 / |C_B(x)|,

where C_B(x) is the fundamental circuit including x. Every spanning
(r+1)-set has exactly one circuit, and deleting any member gives a
basis. This proves the second expression by double counting, even
though an individual x need not lose with probability 1/|C_B(x)|.
Shuffling the labels and running greedy need not sample bases uniformly.

We can instead take a uniform spanning (r+h)-set. Relative to h = 0
the rejection histogram is tilted by binom(d,h). Increasing h by one
reweights the previous law by d−h and normalises. In particular the
mean gain is Var(D)/(E[D]−h) whenever another stratum exists.
The rejection count increases stochastically. We can choose h for
any desired tail objective before seeing prices.

Solve this sample in the reversed dual of its restriction, where
the rank is just h. For L = (1+log* n) log₂²(2+2log* n), the
[repair bound](../repair/SAMPLE_POTENTIAL.md) with an empty prediction and
the [general solver](../general/FLOOD.md) costs expected O(n+h L log₂(2L))
including final filtering. Thus even h of order n/(L log₂(2L))
is affordable in linear comparisons. Use the same calculation in
the opposite polarity to certify winners. Progress adds because
the two kinds of certificates are disjoint. If the combined expected
progress is a fixed positive fraction on every remaining minor,
iteration costs expected linear comparisons by geometric shrinkage.
This is a sufficient condition only.

## Examples and limits

* For m independent parallel pairs, a uniform basis rejects one
  loser per pair with independent probability 1/2. Thus E[D] = m/2.
  A uniform spanning (m+h)-set fills both places in h pairs and
  gives E[D] = h+(m−h)/2.
* In U(r,n) each spanning sample of size r+h is a uniform subset.
  The mean is h+(h+1)(n−r−h)/(r+h+1). This is the **minimum** for
  fixed r,n,h. Count extensions of each spanning (r+h)-set by one
  label. Each larger spanning set receives at most r+h+1 extensions.
  Thus at n = 2r even h = o(n) gives only o(n) mean progress here.
  Ordinary selection handles this family.
* Holding the sampled flat fixed is also allowed. Run the spanning
  calculation inside that flat. No label outside it can be rejected.
  Conditioning on an arbitrary extra sample property need not work.
  For example fixing one particular basis of a parallel pair makes
  rejection depend on which label is cheaper.

[Lean](../../LinearMatroid/FilterLaw.lean) defines the skip/take recurrence
for the joint histogram. It proves the binomial factorisation and
order invariance directly by adjacent swaps from the rank axioms.
The recurrence starts with an empty mask and a duplicate-free list
of all labels. A failed rank test counts as one rejection whichever
branch is taken, and as one sampled rejection only on the take branch.
The moment and algorithmic consequences above are written proofs.
