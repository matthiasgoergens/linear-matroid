# Charge a mistaken nominee to a cheaper competitor

[Affine orders](AFFINE_ROWS.md) require Ω(log² n) bits even to
choose useful rows on a promise where that many comparisons
recover the whole optimum.

The [row test](ROW_DEFECT.md) asks for a small absolute number of
mistakes in every restriction. We can let that number grow with
the suspension set, and test everything in the **original matroid**.
There is a matching interpretation, with an exact rank test even
after learning comparisons. We never have to find the matching.

## One order, all suspensions

Fix a strict order and its minimum basis G. A row is any nonempty
set of labels. For x in R write B(x,R) for the members of R cheaper
than x. Define

    X(H) = {x : some row R containing x has B(x,R) ⊆ H}.

Include x even if x itself belongs to H. Thus each row exposes
its initial run in H and its first member outside H, if any.
Fix integers c ≥ 1 and q ≥ 0. The following are equivalent.

1. For every H, at most c|H|+q members of X(H) lose in M.
2. Choose any distinct losers and one incident row per chosen
   loser. All but q can be assigned to cheaper members of their
   chosen rows, using each label at most c times.

For 2 ⇒ 1 choose witnessing rows for the exposed losers. For the
converse use Hall's theorem with c copies of each label and q
universal spare slots. For each subset of the requests take H
to be the union of its cheaper sets. The subset lies in X(H),
so its neighbourhood is large enough. The assignment can change
when the row choices change. Blockers need not be winners.

There is a useful special case. If at most q nominees outside H
lose **in the restriction away from H**, for every H, then c = 1
works. Restoring H displaces at most |G ∩ H| restricted winners
since G − H survives and the rank cannot rise on deletion.
Inside H at most |H − G| further labels can be wrong. These
two charges add to |H|, even if every row uses the same labels.

In particular any family of complements of flats satisfies 2
with c = 1 and q = 0. The same holds with q errors if the rows
are complements of flats of a substitute N and |G_N − G| ≤ q
on this one order. Apply the zero-error statement in N and
count the changed winners just once.

## Exact test after comparisons

Let P be the transitive strict comparison order. To find the
smallest q working for every compatible order, for each H replace
every incidence x in R by the **marked** test

    (x, {x} ∪ (R − H)).

A test counts only if its marked x is its minimum and x loses
in the original problem. These are precisely the exposed losers,
counted once per label. Run the [backwards rank test](ROW_DEFECT.md#a-backwards-construction)
on these tests, requiring the chosen label to be the mark.
If its maximum length is k(H), the answer is

    max_H (k(H) − c|H|).

This is nonnegative by taking H empty. Neither the order P nor
the rank function is restricted when computing k(H). In particular
suspended labels can still be cheaper witnesses to a loss.

[OrderedRowDefect.lean](../../LinearMatroid/OrderedRowDefect.lean)
proves extraction and realisation for arbitrary marked tests.
The inputs to realisation include one duplicate-free enumeration
extending P, obtainable by topological sorting without weight
comparisons. Take the initial reserved set empty. The theorem
`exposure` verifies the marked substitution above. Ordinary
unmarked tests allow every member as a mark.

## Linear comparison criterion

On each minor of size n prepare O(n) rows in expected O(n) weight
comparisons, optionally in the reversed dual. Suppose at least
δn distinct labels occur among the first d+1 positions of their
rows, for fixed δ > 0 and d ≥ 0, and the assignment condition holds
at capacity c. Put a = 96c and L = d+1. It suffices to have

    q ≤ δn/(192 a^L).

The conditions here need only hold on the actual order for a
guaranteed preparation. To search freely for suitable rows after
comparisons use the uniform test above and certify coverage by
counting possible cheaper competitors.

Start with H₀ empty. Each round take the minimum outside Hᵢ
of each remaining nonempty row, and add the distinct results to
form Hᵢ₊₁. These are L shared set minima calls. Importantly, score
the **cumulative set**. Every label selected in any round up to i
lies in X(Hᵢ), since its original blockers were already suspended
when it was selected. Thus for hᵢ = |Hᵢ|,

    |Hᵢ₊₁ − G| ≤ c hᵢ + q.

Let z be the largest hᵢ₊₁ − a hᵢ over the rounds, or zero if
larger. Then hᵢ₊₁ ≤ a hᵢ + z. By the last round every counted
label has been selected, since every missed round spent a fresh
cheaper competitor. Hence

    δn ≤ h_L ≤ a^L z.

Predict the cumulative set at the best round. Its score with
penalty 96 is at least z−96q ≥ δn/(2a^L). Trim to independence
and apply [noisy prediction](NOISY.md#accumulating-guesses).
This proves exact expected linear optimisation under the criterion.
The algorithm need not know the credited labels or the blockers.

**Initial exceptions.** This also works starting with H₀ = Z,
predicting only Hᵢ₊₁ − Z. Count δn targets outside Z with at most
d cheaper competitors outside Z. The same recurrence gives
z ≥ δn/a^L − |Z|, and the score is at least
δn/a^L − 2|Z| − 96q. The recurrence with arbitrary start is
`growth` in Lean. Thus the [price packing reduction](ROW_DEFECT.md#a-load-test-without-a-common-basis)
works with the new test. For a packing shortfall of γn use
δ = γ/2 and tolerance |Z|, q ≤ γn/(1000 a^L). Search after pricing
for the test and enough targets with few uncertified competitors
outside Z. Abstain if the search fails. Constant success probability
suffices since the uniform test guarantees the score on every success.

## Strict difference on simple graphic matroids

Take m disjoint copies of K₄. In each copy put

    a = 12, b = 13, t = 14, x = 23, y = 24, z = 34.

Learn that both a and b precede both t and x. Use the one row
{a,b,x} in each copy. The first member wins because it is the
first edge incident to vertex 1. Assign any losing member to
its immediate predecessor in this row. The rows are disjoint,
so c = 1 and q = 0 work on every compatible order.

Suspend a and b in every copy. On the order y,z,a,b,x,t within
each copy, the remaining nominee x loses even in the restriction
since y,z already connect its ends. The old uniform restriction
test therefore needs an absolute allowance of at least m = n/6
on these same rows. Each instance is simple and cosimple, and
two disjoint spanning trees partition each copy. This separates
the tests, without implying difficulty for graphic optimisation.

The Hall argument and algorithmic composition are written proofs.
Finding a uniformly effective preparation for arbitrary matroids
is still open.
