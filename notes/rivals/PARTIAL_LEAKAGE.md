# Predict just the groups with few outside competitors

[Certain calibrated partners](CALIBRATED_BRIDGE.md) can hide arbitrary matroid optimisation on one designated label per pair. Every marginal is half, yet all comparisons outside the designated labels together reveal nothing about their answer.

Use independent uniform priorities on [0,1] to choose comparisons,
even though the real order is arbitrary. For i ≠ j write qᵢⱼ for
the probability that j is the label that first spans i in a scan
omitting i. This [symmetric graph](PIVOTAL_GRAPH.md) is computable
without weight comparisons.

Choose disjoint groups g of size at most d ≥ 1, with union U on
an n-label matroid. **Leave the rest ungrouped.** Charge only

    Q = Σ_g Σ_{i in g} Σ_{j outside g} qᵢⱼ.

Thus we pay nothing for interactions entirely among the outsiders.
They may even form one arbitrarily difficult instance.

**Theorem.** With O(|U| log₂(1+d)) comparisons, all internal to the
chosen groups, we can predict the greedy bits throughout U with at
most

    3tn + 2Q/(d t^(d−1))                                     (1)

mistakes on every strict weight order, simultaneously for all
0 < t ≤ 1. The algorithm is deterministic. It uses one common
contraction chosen before any comparisons. Moreover for every union
A of chosen groups,

    λ(A) = r(A)+r(E−A)−r(E) ≤ 2tn + 2Q/(d t^(d−1)).          (2)

Taking t = (Q/n)^(1/d) gives at most 5n(Q/n)^(1/d) mistakes, with
zero by a limit if Q = 0. For fixed d the exponent 1/d is best
possible, even for randomised predictions allowed to sort the whole
outside world separately. When the groups cover everything the
[stronger linear dependence on Q](LEAKAGE_RATE.md) applies instead.

## One shared contraction

For a set C compute the sum of local ranks

    a(C) = Σ_g [r(C ∪ g) − r(C)].

Minimise a(C)+2r(C) by free unweighted search. In every group run
greedy after contracting C, ignoring outsiders and all other groups.
Treat members of C as loops in these tests. This gives a(C) positives.

Let G be the true basis. After contracting C, global greedy loses
exactly r(C) winners counting removed labels, since the contracted
scan only loses winners and has rank r(E)−r(C). Dropping the other
groups and outsiders locally preserves every remaining winner.
Thus there are at most r(C) false negatives **in total**. Subtracting
the true positive count on U gives the error certificate

    mistakes ≤ a(C) + 2r(C) − [r(E)−r(E−U)].                  (3)

It remains to show this unweighted minimum is small.

## Bring the late members forward

Let B be the synthetic greedy basis and p(A) = E |B ∩ A|. Let R
be its uniform-priority prefix through time t. We claim

    E a(R) ≤ p(U) + Q/(d t^(d−1)).                           (4)

For each group separately its local winners after R are precisely
those obtained by moving its late members immediately after R,
preserving their internal order, counting only the late members.
Consider i arriving at s > t. It can gain a win only if it became
spanned by an outsider j arriving at u between t and s, keeping
the earlier group mates at their cutoff s throughout this test.

Condition on these two times. At the switch i,j must be parallel
nonloops over the earlier set. Write hᵢⱼ(u) for the probability of
this event when every other label has inclusion rate u. In our
test only mates of i have a different rate. For any pattern of a
present and b absent mates its probability ratio is

    (s/u)^a ((1−s)/(1−u))^b ≤ (s/u)^(d−1).

Endpoint times of measure zero can be ignored. Integrating both
independent times, this outsider contributes at most

    ∫ₜ¹ hᵢⱼ(u) ∫ᵤ¹ (s/u)^(d−1) ds du
      ≤ qᵢⱼ/(d t^(d−1)),

since the inner integral is (1−u^d)/(d u^(d−1)) and the integral
of h over [0,1] is q. Summing proves (4).

Submodularity gives r(U) ≤ r(R)+a(R). Hence

    r(U) − p(U) ≤ tn + Q/(d t^(d−1)).

In the dual with priorities reversed, B is complemented and q is
unchanged. Indeed the threshold event swaps the same two labels
in the reversed scan. So also

    p(U) − [r(E)−r(E−U)] ≤ tn + Q/(d t^(d−1)).

Adding proves (2), applying the argument to any subfamily.
Using the last bound and (4) in (3) proves (1).

## Why the outside world changes the exponent

Take k groups of d labels, with d−1 private places each, plus m ≥ k
outsiders. Give everyone access to k shared places. This is a
transversal matroid. For any subset its rank is its size minus the
positive part of

    number of complete groups + number of outsiders present − k.

The cut U has connectivity k. With the groups first every member
wins. With outsiders first the last member of each group loses.
Both orders have identical internal orders, including among outsiders.
Any predictor without cross comparisons therefore makes at least k/2
expected mistakes on one of them.

For i in a group, an external threshold partner requires all d−1
mates to have arrived before the kth outsider. Otherwise the shared
places are already full when the final mate arrives and i cannot
be spanned earlier. The probability is

    ∏_{j=0}^{d−2} (k+j)/(m+1+j),

by inserting the mates one by one into the outsider permutation.
Consequently Q ≤ kd ((k+d−1)/m)^(d−1). With fixed d, k ≥ d and
m/k tending to infinity, n = m+kd and Q/n = O_d((k/n)^d),
proving sharpness. One can add m more labels in isolated size-d
groups (take m divisible by d), so U may also have linear size.

## Overlapping groups and the general problem

Suppose at least δn labels have *some* group of size at most d
containing them with outward q sum at most η. Witness groups may
overlap. Take one per marked label and assign every covered label to
the first group containing it, dropping empty parts. An edge split
between two resulting groups crossed the earlier original witness.
An edge to the uncovered set crossed its own witness. Thus Q ≤ 2ηn
by symmetry. All choices are structural.

For fixed δ,d and η ≤ (δ/2000)^d / 2 this yields at most δn/400
wrong bits on at least δn predictions. Choose the more numerous
polarity. Its number of predictions minus 96 times its errors is
at least δn/4. The [noisy answer reduction](../certificates/NOISY.md)
now gives exact expected linear comparisons on any minor- and
dual-closed class satisfying this coverage condition on every
sufficiently large instance.

Equivalently, if the general conjecture fails, there must be a
sequence where for every fixed d and every fixed δ > 0, fewer than
δn labels have such a witness at the stated η. To see the simultaneous
quantifiers, try all tests with d ≤ j and δ = 1/i for i ≤ j. For
each j there must be arbitrarily large instances failing them all,
else a fixed finite portfolio would suffice. Take a diagonal sequence.
This condition alone is weak. Uniform half-rank instances already
have no small groups of low leakage. The value is that we can peel
even a minority of locally predictable labels while leaving the
remaining structure unrestricted.

## Verification

[Lean](../../LinearMatroid/PartialLeakage.lean) checks the likelihood
inequality and the deterministic common-contraction error certificate
with a supplied lower bound on the true count. The integral, dual
argument and reduction are written proofs. [Exact checks](../../scripts/check_partial_leakage.py)
enumerate contractions and pivotal events on 300 small binary inputs
and eight shared-capacity examples.
