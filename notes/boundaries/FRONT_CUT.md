# A rank test at the current prefix

[Marked frontiers](FRONT_EXACT.md) turn the same test into an exact
characterisation and a dynamic programme.

How many new winners can appear if we advance many labels independently?
[Cut decoding](CUT_DECODING.md) tests how well *any* monotone rule
can predict one cut bit given all its possible exchange neighbours.
We can instead use **one specific rule per prefix and next label**.
It reads only competitors available simultaneously. Neither the batch
nor the displaced winners have to be guessed to evaluate the rule.

Fix the transitive order P of learned cheap-first comparisons on M.
Write R(A) for the range of the number of greedy winners in A over
all linear extensions. In an independent batch each label has an old
position and a weakly earlier new position. Every mixture must give a
strict linear extension. Write D for the maximum number of new winners
over such batches, including the choice of starting order.

For a prefix set I, let L be the labels outside I whose P-predecessors
are all in I. For a greedy winner y taken next, predict its membership
in a cut S by

    h(I,y,S) = 1 if I ∪ ((S ∩ L) − {y}) spans y, and 0 otherwise.

Give S a law invariant under complementation. Write e(I,y) for the
probability of a wrong prediction. **If every winning step has error
at least ε > 0, then D ≤ E R(S) / ε.** All quantities here depend on
the unweighted matroid and the transcript. The cut is auxiliary
randomness in the analysis. No actual weight comparisons are needed
to search for a law, though the search can be exponential.

In particular, D ≤ 2 E R(S) if fair bits are jointly independent
within each connected component of (M/I)|L for every I. Indeed the
test asks whether a circuit through y has its remaining members in S.
Those members lie in y's component, which is a clique of the
[possible-exchange graph](../exchanges/SWAP_COMPONENTS.md). Any two distinct
members share a circuit. After I put the rest of that circuit first,
then the pair in either order. The first of the pair wins and the
second loses. This argument needs joint independence only on each
such component separately, even if their union is large.

## Why mistakes help

Fix a starting order with basis B and an independent batch gaining
d labels W. Move only T ⊆ W. Every mover still wins because its
predecessor set can only shrink relative to the all-new order.
Stationary labels can only lose. The displaced set F(T) therefore has
size |T| and grows monotonically with T. Put Y = F(W), of size d.

Write H(S) for the old winners flagged by the test on their respective
old prefixes. Two facts relate this fixed test to the unknown batch.

1. F(W ∩ S) ⊆ Y ∩ H(S). Any mover crossing a stationary winner y
   was available at y's old prefix. To see this, advance that mover
   alone, leaving every prerequisite in its original place. Adding
   still more available labels from S cannot restore a lost winner.
2. |H(S) − S| + |H(Sᶜ) − Sᶜ| ≤ R(S). Advance **all** labels of S
   immediately after their last original prerequisite, or to the
   start if none, preserving old order within ties. This is legal
   because each mover stays after the original positions of all its
   prerequisites. Every stationary y sees exactly I ∪ (S ∩ L).
   Thus precisely H(S) − S are lost outside S and none are gained
   there. The winner count inside S increases by that amount. Doing
   the same for the complement from the original order decreases the
   count inside S by the second term. Take the difference.

Let m(S) count mistakes on Y. By fact 1 the two sides flag at least
d victims counting multiplicity, since the two mover counts sum to d.
Each victim's true bit is positive on exactly one side. Hence

    m(S) + m(Sᶜ)
      = d − Σ_T |Y ∩ H(T)| + 2 Σ_T |Y ∩ (H(T) − T)|
      ≤ 2 R(S),

where T runs over S and Sᶜ. Averaging gives Σ_{y∈Y} e(I_y,y) ≤ E R(S),
which proves the claim. This also allows exceptional steps. For τ > 0,

    τ d ≤ E R(S) + Σ_{y∈B} max(0, τ − e(I_y,y)).

The law may even depend on the starting order as long as this bound
is uniform over starts. [Key flood](../general/KEY_FLOOD.md) would give expected
linear comparisons if on every minor we could learn P in expected
linear comparisons with expected bound on D of order n/(H log₂²(2H)),
H = 1 + log* n. Finding such comparisons remains open.

## Optimising a common law

Use a nonnegative weight w_A per complementary pair. Let q(I,y,A)
be the number of mistakes at that step on the two sides. Then

    D ≤ 2 Σ_A w_A R(A)
        + max_order Σ_{winning steps} max(0, 1 − Σ_A w_A q(I,y,A)).

Indeed each victim contributes at least one between its weighted
errors and the shortfall. The maximum is a longest path on prefix
sets. Minimise the bound by a linear programme with objective
2 Σ_A w_A R(A) + p_E, where E is the ground set. Set p_empty = 0.
For each available y impose p_{I+y} ≥ p_I and, for winning steps,

    p_{I+y} ≥ p_I + 1 − Σ_A w_A q(I,y,A).

This works because winning, availability and the test all depend
only on I and y. The programme may have exponentially many variables
and constraints. Scaling rational weights to integers gives the
multiset version below.

## Four chains where the distinction matters

Use the uniform matroid of rank 2ℓ on four disjoint chains of length
ℓ, a multiple of eight. The exchange graph is complete four-partite.
For two labels in different chains, place their predecessors first,
then fill to 2ℓ−1 with prefixes of the two remaining chains. The
chosen labels can now compete for the last place.

In each chain repeat an eight-position pattern. Select one member
of each consecutive pair according to one of four bits. Choose the
first three chains' bit vectors U,V,W independently and uniformly.
The fourth is T(U xor V xor W), where T replaces each bit by the XOR
of the other three. T is its own inverse and fixes the all-ones
vector, so the law is complement symmetric.

* The other three chains determine every bit of the missing chain.
  On the support their patterns have constant size, hence form an
  antichain. Taking the upward closure of positive examples gives
  a monotone predictor with zero error for every label in the old
  bound.
* Any one bit per chain is jointly independent. Even after revealing
  one coordinate of each source vector, each fourth-chain coordinate
  still uses fresh independent bits. Each frontier contains at most
  one position per chain. Thus the new test has error 1/2 everywhere.
* Winners form four prefixes of total size 2ℓ. Each prefix deviates
  from half its length by at most 1/2 in cut count. Hence R ≤ 4 and
  D ≤ 8 independently of ℓ.

This separates the tests **for the same law**. Independent patterns
across chains would work even with the older bound.

## Verification

[FrontCut.lean](../../LinearMatroid/FrontCut.lean) proves coverage, the
advance construction, the two-sided loss and mistake bounds, and
the multiset certificate in `FrontCut.cap`. With k positive, it
charges twice the sum of the ranges plus the sum over old winners
of k minus their total two-sided mistakes, truncated at zero.
A bill at most kD for every start implies the independent batch cap D.
The probability, circuit, LP and example discussions are on paper.

Run `python3 scripts/check_front_cut.py` for all cuts on 926 starting orders
from 100 seeded five-label binary instances and all 4096 patterns of
the length-eight example. The latter give 250 cuts of range two,
2092 of range three and 1754 of range four.
