# Hard priors must resist splitting at every scale

[The split game](SPLIT_GAME.md) gives a two-way test using this reward without requiring any membership reports.

Suppose expected linear comparisons fail, even just within a fixed
minor-closed class. Let A(N) be its worst exact Las Vegas comparison
rate per label through size N. We can adjoin the dual class without
changing A, by reversing the order and complementing the answer.

Here is an extra promise in the [four-reference test](FOUR_REFERENCES.md).
Fix any nonnegative weights w₀,w₁,… summing to one. At each sufficiently
large A(N) there is a hard prior as in that test with the following
additional properties. All constants are absolute. Write n ≤ N for
its size, G for its optimum, f(S) = r(S) − E|S ∩ G|, and
s = min(|S|, n−|S|). Choose any positive integer b with 2b ≤ N
and A(2b) sufficiently small compared with A(N). Then n > 2b and
**on every nontrivial cut**, with j = floor(log₂ s),

    f(S) ≥ c [min(s,b) + s wⱼ].                               (1)

The same holds for the other side. Their sum is the unweighted
connectivity λ(S) = r(S)+r(E−S)−r(E). For instance take
wⱼ = 1/((j+1)(j+2)). The connectivity grows at least as fast as
s/log²(2s) on *all* scales, and linearly up to b. By the
[general bound](../general/FUTURE_TREES.md), b can be a tower of
twos of height floor(c' A(N)/log₂(2+A(N))) for small enough c'.

The bound is on a single prior and a single matroid for the chosen
profile. Different profiles may give different instances. We do
not obtain a constant expansion ratio at all scales.

## Exposing many pieces adaptively

After P expected comparisons give any list of problems in the class
on disjoint sets partitioning the labels, with sizes mᵢ. Suppose the
combined greedy answer has e expected bit disagreements with G.
No actual solutions need be computed. Then

    E Σ_{i other than a largest part} min(mᵢ,b)
        ≤ O(P/A(N) + e).                                      (2)

This applies, for example, to the components of the common face of
the posterior, with e = 0. Give a point per common tight set containing
a label and maximise total points. The maximisers are precisely the
bases filling all those sets, since G simultaneously fills them.
The score levels give ordered slices, each a minor. Split those into
components. The true optimum remains feasible and thus optimal.

One may also perform a whole tree of binary splits, interspersing
comparisons. At each split of a current problem promote one chosen
side, taking its restriction and contracting it on the other side.
Then e in (2) can be replaced by twice the expected sum of the
conditional slacks of the promoted sides in their current problems.
Indeed the [two exterior identities](FOUR_REFERENCES.md#guess-one-thing-and-contract-another)
give that Hamming cost at each split, and the triangle inequality
adds it over the tree. Every comparison and split can depend on
previous observations. For repeated exact splits there is just
one comparison bill for the final partition.

In particular, exposing even **one** exact split with both sides
of size at least b with probability p requires Ω(pb A(N)) expected
comparisons. This includes splits that depend on the order and need
only work on the support. With P = o(b A(N)) and e = o(b), a single
piece retains n−o(b) labels in expectation up to truncating the loss
at b. A rare total fragmentation need not have small uncapped loss.

## Put a discount on smaller prediction problems

Use the [four-reference dichotomy](FOUR_REFERENCES.md#a-dichotomy-at-each-size-ceiling)
with the same numerical constants. The only change to each ceiling is
to replace d m by

    D(m) = d m − γ F(m),     γ = d/4096,
    F(m) = (min(m,b) + Σⱼ wⱼ min(m,2ʲ))/2.

F is increasing, subadditive, 1-Lipschitz, and zero at zero. At
finite N the infinite tail is just one linear term. For every prior
through N require

    V ≤ D(m) + η W

with equality on a nonempty instance. Here W sums the membership
variances and V minimises errors plus a per comparison, including
the usual paid calls in the learner branch only. Use the original
paid fee λd per label. Restrict paid calls to the enlarged class.
We justify the change of ceiling explicitly.

* Without a learner at rate κ A(N), d = 0.29. At zero price the
  new bound is strict. At price 1/(κ A(N)) it must fail somewhere,
  by the same minimax argument since D(m) ≤ d m.
* With the learner use d = 1/8192. Price one still suffices to
  exceed the target on a fair parallel pair. The class contains
  such a minor if any comparison is needed, by contracting a
  circuit down to two labels. The [paid rate proof](PAID_BOX.md#1-a-local-record-with-paid-calls)
  still gives a ≤ K/A(N), since the uniform predictor bill only
  decreased. The sample solves, square repair and all recursive
  minors stay in the enlarged class. In either branch continuity
  gives the desired price.

Solving the maximiser exactly gives a A(n) ≥ d−γ. Thus a is of
order 1/A(N), and choosing A(2b)/A(N) sufficiently small forces
n > 2b. If the maximiser belongs to the added dual class, reverse
the order and complement all bases to return to the original class.
This sends f(S) to f(E−S) and preserves the prefix promise by
complementing final segments.

## The joint charge

After P expected comparisons, guess q labels and use child problems
of sizes mᵢ on the remainder. Write e₀ for mistakes on guesses and
e for disagreement of the exact child answers with G there. Counts
inside E may be random. As in [local compression](LOCAL_RECORD.md#charge-a-compression),
run the conditional predictors on the children. Summed expected
variances are at most W minus the expected squared posterior movement
B, plus E e. This follows by total variance and the 1-Lipschitz
bound on bit variance. The child errors lift at extra cost e₀+e.
Subtract the parent identity to get

    d E q + γ E[Σᵢ F(mᵢ) − F(n)] + η B
        ≤ aP + E[e₀ + (1+η)e].                               (3)

Parent-paid requests, when allowed, add λd times expected requested
size to the right. A child request can be used directly by the parent.

For q = 0 every cap has a nonnegative contribution. At cap b the
excess is Σ min(mᵢ,b) − b. If a largest part has size at least b
this equals the sum over all other parts. Otherwise it is n−b ≥ n/2.
This proves (2). For a binary split the excess at b is min(s,b).
At cap 2ʲ it is 2ʲ > s/2. Take P = 0 and e of expectation 2f(S)
to prove (1), for example with c = γ/(8(1+η)).

## Keeping all four references

By subadditivity Σ F(mᵢ) ≥ F(n) − q. So (3) retains the old local
charge with coefficient d−γ on reports, and the same movement bound
when nothing is reported. For forced guesses e ≤ e₀ as before.
The penalty 32768 still covers (2+η)/(d−γ) in both branches.

In the branch without a learner the exterior cancellation argument
now gives (d−γ)m ≤ (1+η)(r(S ∪ X)−r(S)+2f(S)) for X disjoint
from S of size m. This still gives the required 0.251 floor up to
the slack term. In the paid branch keep the original sample rates.
At most m labels are reported, so after division by d the discount
loses at most m/4096 in [the sampling inequality](PAID_BOX.md#2-sample-in-any-slice).
The coefficient left over satisfies

    1/2 + 1/128 − 1/512 − 1/4096 > 2(1+1/256) · 0.251.

Thus the same box and rounding proof works. In particular (1) can
be imposed in the decision test without weakening its equivalence.
Only the four-reference and connectivity promises are needed if
one wants to specify the test without conditional slacks.

## A consequence for classes

It suffices to win that test on matroids of arbitrarily high fixed
connectivity order, in addition to the profile above. Indeed every
circuit and cocircuit has size at least 1+(d−γ)/a by finding its
worst label and reporting it. Hence sufficiently small sides are
independent and coindependent, with λ(S) = s. For any fixed k, take
b large and then A(N) sufficiently large. For s ≥ k/(2c) use (1)
on both sides, and below that threshold use λ(S) = s. Thus
λ(S) ≥ min(k,s) everywhere.

For example, a minor-closed class has expected linear comparisons
if every sufficiently large member has a cut with smaller side
s tending uniformly to infinity and λ = o(s/log²(2s)) uniformly.
Otherwise the preceding hard sequence contradicts this separator
condition. This is a sufficient condition, and dense uniform
matroids illustrate why it cannot be necessary.

[Lean](../../LinearMatroid/CapRecord.lean) checks the single-cap split
and partition inequalities, the record subtraction, report discount,
sampling margin and largest-part estimate. The choice of prior,
algorithm composition, weighted summation and asymptotic conclusions
are written arguments.
