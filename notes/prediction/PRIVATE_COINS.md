# Shared witnesses can only improve the sampling guarantee

[Circuit peeling](PEEL_SAMPLE.md) lets the proof choose its own order and charge a shared rank direction once.

The [split sampler](SPLIT_SAMPLE.md) used disjoint certificates to
test many proposed layouts with one sorted sample. Disjointness can
be dropped entirely. The reason is a sampling inequality that does
not mention matroids.

## A sampling lemma

On a finite ground set retain each label independently with probability
p and call the sample S. Let f be nonnegative and monotone, increasing
by at most one per inserted label. Give a list of certificates Wᵢ,
allowing repeats. Suppose for every T

    f(T) ≥ #{i : Wᵢ ⊆ T}.

Then **f(S) stochastically dominates the sum of independent Bernoulli
variables with probabilities p^|Wᵢ|**. This compares every upper tail.
It does not claim that the certificate events themselves are independent.
For example if all m certificates are the same singleton, the hypothesis
forces f even on the empty sample to be at least m−1.

For a set J of certificate indices put

    v(J) = |J| − |(⋃_{i in J} Wᵢ) − S|.

Adding the missing labels and then removing them proves f(S) ≥ max v.
View a missing label as costing one whenever J meets its list of users.
The score v is supermodular since coverage is submodular.

**Splitting one coin.** Replace one label by two independent copies
serving user sets D and E whose union was its old user set.
Condition on all other coins. Fix an integer threshold t and write u(J)
for the score before charging either copy. If max u < t, neither
model succeeds. If the original model succeeds even with the label
missing, its probability is already one. Otherwise max u = t,
and every maximiser meets D or E.

The intersection of all maximisers also maximises u by supermodularity.
It therefore meets at least one of D and E, say D. Every maximiser
meets D. The model with copies must sample the D copy to reach t.
Its success probability is at most p, exactly the original chance.
This proves the comparison conditionally and hence unconditionally.

Keep splitting until each incidence has its own coin. Now maximising
v simply takes all fully sampled certificates. A certificate with
missing copies has nonpositive net value, and its cost cannot be
shared with another. The events now are independent, proving the
claim. The same proof permits different probabilities per label.

## Exact tail for a proposed split

Use a strict cheap-first order on M. Fix X, write Y = E − X and
let A and B be the local greedy answers in M|X and M/X. Let G be
the full answer. Use the earlier score

    d = r(X) − |X ∩ G|,
    z = deficit of X ∩ S after contracting X − S and deleting Y − S.

For positive integers a,c, mark as exceptional

* each x in A whose fundamental cocircuit in M|X has size > a,
* each y in Y − B whose fundamental circuit in M/X has size > c.

Let h be the total number marked. Then for each fixed order

    d ≥ z   pointwise,     z ≥st Binomial(max(0,d−h), p^(a+c)).    (1)

In particular the exception penalty h is paid **before** thinning.
Neither the labels marked nor the two local answers need to be
known by the tester.

### Removing the exceptions

Contracting inside X and deleting outside X only decrease its deficit,
by the [two counts](SPLIT_SAMPLE.md#why-partial-observation-is-sufficient).
One such operation decreases it by at most one. Deleting an outside
winner can introduce at most one new winner, and the contraction
statement is dual. Equivalently use the one-element greedy update.

For analysis contract the marked members of A and delete the marked
nonmembers of B. The new loss is at least d−h. The local answers
are unchanged on remaining labels, and so are all remaining fundamental
certificates. Indeed contracting a basis member preserves all other
fundamental cocircuits on that side by the exchange test, and deleting
a nonbasis element preserves all other fundamental circuits. The
opposite local minor is unchanged in each case. Applying these same
operations to the sampled minor can only lower its score. It remains
to prove (1) without exceptions.

### Two applications of the lemma

First keep all X and only sampled Y. As a function of the sampled Y
the deficit is monotone with increments at most one. Each of the d
right gains, the labels of G in Y outside B, has its circuit at B
as a certificate. If entirely sampled it still wins after deletion,
yet loses after contracting X because the other circuit members are
cheaper. All these statements hold simultaneously for every subset
of the gains. The sampling lemma gives domination of Binomial(d,p^c)
for the intermediate deficit j.

Now condition on the Y sample, and switch to the j left losses,
members of A missing from the intermediate optimum. As a function
of sampled X the deficit again has increments zero or one. For each
left loss use its cocircuit at A. When entirely sampled, x remains
a local winner because the complementary hyperplane contains all
contracted and all cheaper X labels. It still loses globally because
adding contractions preserves losses. The conditional lower bound is
Binomial(j,p^a). Composing the two bounds gives (1), since every
binomial upper tail is increasing in the number of trials.

We may use any cheaper spanning circuit or any cocircuit on which
the target is cheapest in the no-exception argument. For the stated
exception removal we used fundamental certificates to ensure stability.

## Screening and exact recovery

Use one sample for all L proposals and let q = p^(a+c). For a uniform
exception bound h, choose the minimum observed z. Then

    E d(chosen) ≤ h + 2 (ln L + (ln 2) min d) / q.                 (2)

Indeed E[exp(q(d−h)/2) 2^(−z)] ≤ 1 by (1) and 1−q/2 ≤ exp(−q/2).
Sum over proposals, keep the chosen term, use z(chosen) ≤ min d
and apply Jensen. No independence between proposals is required.

There is also an adaptive penalty. Give each proposal i a positive
public weight wᵢ summing to one and a public upper bound hᵢ on its
exception count. Minimise

    hᵢ + 2 (ln(1/wᵢ) + (ln 2) zᵢ) / q.

The expected true loss is bounded by the same minimum with dᵢ in
place of zᵢ. To see this, multiply each exponential term above by
wᵢ and sum. The chosen true loss minus its observed penalised score
has nonpositive expectation. One can bound hᵢ structurally by
maximising over local bases, using free computation.

For fixed a,c take p = 1/ceil(log₂(2n)). Sorting costs expected O(n)
comparisons. With linear local solvers, [repair](../repair/REPAIR_FRONTIER.md)
gives exact expected linear comparisons if the right side of (2) is
O(n/D), where D = b(1+log₂ b) and b = 1+log₂(1+log₂ n).
For example the restriction components may have corank at most a−1
and contraction components rank at most c−1. Fundamental sizes then
obey the bounds for all orders and greedy on the smaller side of
each component costs linear comparisons for fixed a,c. This follows
by maintaining a basis of the processed prefix, discarding the dearest
member of each new circuit, in the reversed dual when appropriate.

## Two extremes

* **Heavy overlap.** Take X and Y of size m+1 each and rank m+1
  with all rank-sized sets except X bases. Basis exchange holds
  since at most one possible replacement is forbidden, and a sole
  replacement gives the other basis. Put all Y first. The restriction
  to X is one circuit and M/X is a single parallel class. All m left
  certificates share the last member of X and all m right certificates
  share the first of Y. On either side at most one of these
  fundamental certificates can be packed disjointly.
  Nevertheless (1) guarantees Binomial(m,p⁴).
* **Sharp exponent.** In a binary vector space take Y to be c unit
  vectors and X to consist of *a* parallel copies of their sum. Put Y first.
  The deficit is one. If any X is contracted, the remaining X are
  loops. If any Y is deleted, the remaining Y cannot span the sum.
  Thus the deficit survives exactly when all a+c labels are retained.
  Independent direct sums give equality in (1) for arbitrary d.

This is a bound on this sampler. It does not rule out a better
comparison algorithm. In particular, an arbitrary matroid need not
come with a short menu having these local certificate bounds.

## Checks

[PrivateCoins.lean](../../LinearMatroid/PrivateCoins.lean) checks
uncrossing, the threshold argument and the tail comparison for a
coin split anywhere in a list of independent rational-rate coins.
[SplitSample.lean](../../LinearMatroid/SplitSample.lean) checks the
two counts and their monotonicity. Iteration to private copies,
the matroid application and menu analysis are written proofs.
The [checker](../../scripts/check_private_coins.py) enumerates witness
families, computes exact tails on small matroids and checks equality
in the binary example.
