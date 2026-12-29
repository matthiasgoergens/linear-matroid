# One fixed balanced partition for a hard prior

[Shared exceptions](SHARED_EXCEPTIONS.md) bounds all ordinary flips together and restores local prediction hardness throughout a public refinement.

If linear expected comparisons fail, there are hard priors on which
**before making a comparison** we can publish a balanced ordered
partition into a tower of buckets. On each actual order remove one
exceptional set of expected size O(n/R). All remaining labels occur
in the published bucket order. Within each bucket anything goes.

The reciprocal price R is comparable to the worst exact comparison
rate through the size ceiling, as in [local records](../prediction/LOCAL_RECORD.md).
The prior is chosen afresh. The guarantee concerns neither every
prior nor every order in its support individually.

Consequences for the same fixed partition, with h exceptions on a draw:

* Stable grouping by **any** coarsening into consecutive runs changes
  at most h winners (at most 2h membership bits). This holds
  simultaneously, even for coarsenings chosen in hindsight and even
  for any other matroid on these labels. The changed winners may differ.
* At every frontier of a tree whose leaves are the buckets in order,
  the union of the true greedy slice answers is within 2h bits of
  the original answer. No charge proportional to depth occurs for
  the **maximum** over frontiers. A sum over frontiers is different.
* At every bucket boundary the true prefix of that cardinality and
  the published prefix differ by at most 2h labels. The bound holds
  at all intermediate ranks with an extra ceiling(n/k) labels if
  one uses the preceding boundary.

For the first assertion the surviving subsequence is unchanged by
stable grouping. Each pair of the [inversion matching](../exchanges/INVERSION_MATCH.md)
hits an exception and the pairs are disjoint. The second follows
by the greedy slice identity. For the third, the two equal-size
prefixes cannot both have a nonexceptional label absent from the
other, since that would be an inversion. These are consequences
of agreement of the **orders**, independent of rank slack.

## Charge for improving order advice

Write A(N) for the worst exact Las Vegas comparison rate through
size N. Fix a number k of buckets **before** selecting the record.
On m labels prescribe capacities by dealing m counters round-robin
into k bins starting at the first. Empty bins are allowed. For
a prior π define

    U(π) = min over assignments respecting capacities
           E_π [fewest deletions leaving nondecreasing bin numbers].

The loss is in [0,m] and is concave and continuous in the prior,
being the minimum of finitely many linear functions. After removing
q labels, the expected U on the surviving posterior is at most
the old U plus E q. Indeed restrict the old assignment after observing
which labels remain. Each new capacity is at most its old value,
and they have fallen by q in total. Move surplus labels to deficient
bins, moving at most q. Delete these additional labels as well as
any old exceptions still present. This works even for removals
chosen using a comparison transcript. Keeping k fixed across sizes
is essential to this argument.

Use V = minimum expected bit errors plus a times comparisons and
W = sum of membership variances. Over sizes 1 through N, matroids
and priors, tune a so the maximum of

    (V − 0.001 W − 0.0001 U) / m

is 0.1736. At a=0 the maximum is nonpositive, at a=1 a fair pair
suffices for N ≥ 2, and continuity follows by pruning repeat queries.
As in the local record proof R = 1/a satisfies A(N) = Θ(R), uniformly
in k. The lower bound A(N) ≥ 0.1736 R follows by solving the maximiser.
For the upper bound V ≤ 0.17395 m everywhere, so finite minimax
and rounding give prediction at 0.174 m errors with O(Rm) expected
comparisons. Use [ticket repair](../repair/TICKET_REPLAY.md) at this
fixed accuracy. Only absolute constants are used.

At a maximiser, after c expected comparisons with transcript T,

    0.001 E ‖p_T−p‖² + 0.0001 (U − E U_T) ≤ c/R.               (1)

Here p is the membership mean. Run a best predictor conditional on
T and apply the ceiling to every posterior, using total variance.
Both terms are nonnegative. For a batch of q guesses with e errors
and s errors spilled onto other labels after forcing, the same
argument with the residual minor gives

    0.1735 E q ≤ c/R + E[e + 1.001 s] ≤ c/R + 2.001 E e.        (2)

Indeed the residual W increases in expectation by at most E s by
the variance Lipschitz bound, and U increases by at most E q as
above. The parent pays e+s beyond the child's error. This retains
the two estimates needed by [direct gap search](DIRECT_GAPS.md).

## Make a posterior proposal and then forget the transcript

Suppose R is large. Set s = ⌈kR⌉ and assume

    s log₂(2s) = O(n),   max(1,A(⌈log₂(2s+1)⌉)) ≤ R/40.         (3)

Sort s independent uniform draws with replacement, using each
distinct label once. Use the singleton pivots and their gaps.
By direct gap search, O(n) expected comparisons including this
preparation recover exact addresses except for H identified holes,
with E H = O(n/R). In that proof the public nomination inequality
is prior-independent and its final charge uses just (2). Thus
it applies to the modified maximiser without assuming any transfer
of U to arbitrary auxiliary matroids.

The holes depend on the transcript. Cutting the known labels at
fixed counts could select unusually large gaps. Instead use a
second order to place the cuts.

Draw an independent completion conditional on this transcript.
Publish its exact balanced rank bins. Delete the holes on the real
order. Among known labels the only inversions between the two
orders are inside sample gaps. Delete all known labels in gaps
straddling a prescribed rank boundary on the **completion**. Every
remaining known gap lies in a single bin, so there are no remaining
inversions across bins. This is a valid random proposal independent
of the true order conditional on T, so expected posterior U is no
larger than its expected loss.

Unconditionally the completion and sample have exactly the original
joint law. At a prescribed cut, the expected length of a straddling
gap is at most 2n/(s+1). On either side the chance of missing the
nearest j positions is (1−j/n)^s, and summing is bounded by the
integral. Thus

    E U_T ≤ E H + 2kn/(s+1) = O(n/R).

Equation (1) now gives U = O(n/R). Take a minimising **fixed**
assignment at the root. Neither the sample nor the comparisons
are needed to use it. Finding the assignment may use the full prior
and arbitrarily expensive structural computation.

## How many buckets?

For large A(N) take any k with log* k ≤ c A(N)/log₂(2+A(N)) for
a sufficiently small absolute c. This choice uses only the ceiling,
not the maximising size n. By the [general bound](../general/FUTURE_TREES.md)
and A(n) ≥ 0.1736 R, log* n ≥ c' R/log₂(2+R). Since R = Θ(A(N))
uniformly, choosing c small gives ample room for sorting s draws
and makes the general rate bound at ⌈log₂(2s+1)⌉ at most R/40.
This proves (3). A single partition also gives all its coarsenings,
without changing the prior.

The remaining obstacle is inside the buckets. A hard law may already
be largely ordered at coarse scales. The proof does not keep its
full price after recursing on a bucket, and k can be much smaller
than n. There is no arbitrary-matroid linear algorithm here.

[Lean](../../LinearMatroid/PublicBuckets.lean) checks the surplus count,
the record charges in scalar form and the fact that each greedy
disagreement pair hits the same exceptions under any stable
coarsening. The posterior resampling, minimax and asymptotic
arguments above are written proofs.
