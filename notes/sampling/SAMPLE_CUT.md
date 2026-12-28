# The two sides of Karger filtering measure a random cut

[The exact filtering law](FILTER_LAW.md) gives the entire distribution
of Karger rejection counts from the rank-size table, even conditional
on sample rank and size. A uniform basis needs no recursive solve.

[Correlated filters](FILTER_COUPLING.md) separate the paid sample
from the rank analysis by coupling a different extension to each
label. Sampling pairs together gives a linear net gain on a family
where the ordinary independent filter loses at every rate.

[Paying for exact calls](../prediction/PAID_DENSITY.md) lowers the critical rank
fraction bound to 3/4 plus any fixed positive constant. At the
endpoint a random dual restriction has nearly fair winner marginals.

Fix a matroid M of rank R on n labels in any fixed strict order. We
minimise. Include each label independently in S with probability p > 0.
Write Lₓ for the set strictly cheaper than x. A test against a set A
succeeds when adding x to A raises its rank.

## One-sided certificates

Solving the restriction M|S gives F. Every member of S outside F
is rejected globally, since cheaper members of S already span it.
The chosen members of F are provisional. Applying the same observation
to the reversed dual restriction certifies global winners.

[Karger filtering](../../THEORY.md) extends the rejection test to **all**
labels. Keep x iff it passes against Lₓ ∩ S. We can test this using
F because greedy spans every sampled prefix. The keep decision does
not use x's own sampling coin. Inside S the kept set is exactly F.
Consequently, with K the set kept,

    p E|K| = E rank(S),
    p E[#certified rejections] = E[|S| − rank(S)].

The second identity says exactly how much the filter amplifies the
expected number of certificates obtained inside S alone.

## Use the same sample in both directions

Run the primal and reversed dual filters on S. Equivalently use the
following two tests in M, with T = E − S.

* The weak test conditions on Lₓ ∩ S.
* The strong test conditions on Lₓ ∪ (T − {x}).

The latter is the complement of the dual keep decision, by the dual
rank formula. Failure of the weak test certifies rejection. Success
of the strong test certifies selection. The remaining set U consists
of labels passing the weak test and failing the strong test.
Diminishing returns proves soundness since the actual greedy test
conditions on Lₓ, between the two sets.

**Identity.** For λ(S) = rank(S) + rank(T) − R,

    p E|U| = E λ(S).

Indeed, inside S the weak winners form the greedy basis of M|S and
the strong winners form the greedy basis of M/T. These bases are
nested, so |U ∩ S| = λ(S) for every sample. Whether x lies in U
is independent of x's coin. Sum over x. For independent unequal
probabilities the same proof gives ∑ₓ pₓ Pr[x ∈ U] = E λ(S).

This expectation is independent of the weight order. Also, changing
the coupling between primal and dual samples while preserving their
individual laws does not change the expected total undecided count:
the two certified sets are always disjoint. In particular at p = 1/2
we may use complementary samples. The pointwise cut identity above
uses the same sample.

## Exactly how much progress at half sampling?

For n = 2r and p = 1/2 the expected number certified is

    n − 2 E λ(S) ≥ 2 E abs(|S| − r) = n binom(n,r) / 2^n.

Here λ(S) ≤ min(|S|, n−|S|). For the last equality, sum over j > r
and use (j−r) binom(n,j) = r [binom(n−1,j−1) − binom(n−1,j)].
The sum telescopes. The balanced uniform matroid attains equality
for every weight order. Thus the worst expected progress is asymptotic
to √(2n/π). When r > 0 equality forces every r-subset to have λ = r,
hence both halves independent and R = r. This characterises U(r,2r).

There is a practical distinction between this filter and the
[local cut solver](../entropy/LOCAL_ENTROPY.md). Solving both endpoints on both
sides of a fixed cut leaves exactly 2λ(S) labels. The two filters on
a common random half have the same expected residual size, using
only the sampled endpoints plus the two global filtering steps.
Neither calculation pays for solving the endpoints. Even two half-size
recursive solves already consume the original population in expectation.
The √n example concerns the progress of these tests alone; selection
solves the uniform case directly in linear comparisons.

[SampleCut.lean](../../LinearMatroid/SampleCut.lean) proves the sandwich,
the pointwise endpoint identity, independence from the label's own
coin, and both expectation identities for half sampling as sums over
all subsets. It uses only the rank axioms and distinct labels. The
general probability and extremal calculations here are written proofs.

[Adaptive switching on staircases](HYBRID_STAIR.md) shows why fresh
half-samples and pivot scans can stall together, and how a paired
sample escapes the bound.
