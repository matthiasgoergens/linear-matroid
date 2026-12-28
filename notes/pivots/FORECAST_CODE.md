# Paying for every rank forecast with one sort

[Forecasting whole bucket addresses](REVERSE_FORECAST.md) removes
the logarithmic penalty on each interval's random-half deficit.
A backwards count gives a deterministic sorting bound and an
expected comparison bound for stopping at unordered buckets.

The [pivot algorithm](PREFIX_FORECAST.md) paid linear overhead at
each level even when its predictions were excellent. We can remove
that repetition. Under its hereditary power bound this improves
O(n log log n) expected comparisons to **O(n) deterministic comparisons**.
In fact we can allow exceptional intervals at every scale.

The result is pointwise. One deterministic comparison tree for a
given matroid is correct on all strict orders. It gets the bounds
below without being given the order statistics, the interval minors,
the best decomposition or a promise. Its compilation can be enormous.
Only comparisons cost anything.

## A sufficient condition in terms of random halves

For each consecutive interval I in the unknown order, contract
everything earlier and restrict to I. In this minor take a fair
independent sample R and write

    u(I) = E[|R| − r(R)],       v(I) = E[r(I) − r(R)],
    h(I) = u(I) + v(I).

This last number is the expected minimum symmetric difference from
R to a basis. Keep a largest independent subset of R and extend
it. No basis can retain more. Equivalently u and v are the expected
sample nullities in the minor and its dual.

Let h_m be the arithmetic mean of h(I) over **all** intervals of
length m. For t in [0,m] put F_m(t) = t log₂(em/t), with F_m(0)=0.
The algorithm sorts, hence also optimises, in

    O(n + n ∑_{m=1}^n F_m(h_m)/m²)                            (1)

comparisons. For example, h_m = O(m^α) for any fixed α < 1 suffices
for linear cost. Even h_m = O(m / log^{1+δ}(m+1)) suffices for any
fixed δ > 0. The latter series is bounded by a constant times the
sum of (1+log log m)/(m log^{1+δ} m) away from the first few terms.

The same conclusion and bound hold with h_m replaced by b_m, the
mean over length-m intervals of their average prefix costs b from
[the previous theorem](PREFIX_FORECAST.md). Either condition alone
works. In particular a power bound on all interval averages suffices.
Section 4 below also treats a bound imposed only along the previous
balanced slicing recursion.

## 1. Describe a split by what went wrong

Consider any binary tree splitting the true order into nonempty
consecutive pieces down to singletons. At a node of size m denote
the early child by A and the late one by B. Use the node minor.
The decoder has the node's label set and all earlier labels, so
knows this minor even without knowing the earlier internal orders.

Reveal the bits of A in fixed public label order inside the node.
Predict each using the [rank forecast](PREFIX_FORECAST.md), taking
the conditional probability of raising rank with the previous yes
labels and a fresh fair subset of the future labels. Predict yes
when this probability is at most one half. The number d of mistakes
is at most

    4c(A),     c(A) = u(I) + r(A) − |A|/2.

The tree can send just the mistake positions. The decoder runs the
predictor and flips exactly these bits, recovering both children
and even the position of the cut. Then recurse left and right.
Use a node/leaf bit and either of these packet formats.

* Send one bit before each mistake index, then a terminating zero.
  Each index takes floor(log₂ m)+1 bits. The node costs exactly
  2 + (floor(log₂ m)+2)d bits.
* Send d in floor(log₂ m)+1 bits, then the index of the mistake
  subset among the binom(m,d) choices. Round the second length up.
  Including the tag, this costs O(log(m+1) + F_m(d)), by the
  binomial bound.

Choose a format once for the tree. One extra initial bit permits
trying both. The codes are self-delimiting. For each permutation
choose one shortest description over all trees, breaking ties
publicly. Its length L gives a mass 2^(−L). These masses sum to at
most one, since no codeword is a prefix of another. The choices
are made for **all** permutations using no unknown comparisons.

## 2. Use the code without receiving it

Insert labels in a fixed public order. At each insertion group the
still possible permutations by insertion slot in the known chain.
Probe a weighted median slot using at most two comparisons with its
neighbours. On failure the remaining side has at most half the
current mass. On success proceed to the next label using just the
mass of that slot. One can stop immediately with a single slot.

Across all insertions the true order retains its initial mass, so
at most L probes fail in total. Thus **2n + 2L comparisons** suffice.
The compiler can sum the masses by enumeration. No randomness,
prior on inputs or promise of a short code is needed. Allowing an
additional uniform code gives O(n log(n+1)) even on poor forecasts.

## 3. Why the children can pay

At any split the following identity uses the same R in both children,
with r referring to the parent minor.

    c(A) + E[r(R) + r(A) − r(R ∩ A) − r(R ∪ A)] = v(A) + u(B).

Indeed the two child costs on the right are the expectations of
r(A) − r(R ∩ A) and |R−A| − r(R ∪ A) + r(A). The bracket is the
nonnegative [release gap](../rivals/RELEASE_GAP.md). Consequently

    d ≤ 4(v(A) + u(B)) ≤ 4(h(A) + h(B)).

For a compact node packet this gives a cost of

    O(log(m+1) + F_|A|(h(A)) + F_|B|(h(B))
                 + h(A) log(m/|A|) + h(B) log(m/|B|)).

There is a simpler way to sum it that avoids the ratios. Use a
randomly shifted dyadic tree, **only for the length analysis**.
Take a power of two N with n ≤ N < 2n. Start with a complete tree on
2N positions, place the n labels in true order at a uniform offset
from 0 through N−1, and prune empty children and unary branches.
At scale m = 2,4,…,2N there are at most two truncated boundary
nodes. They can cost O(m) each, a geometric sum. Every full node
has equal halves, so the two ratios are just 2. A fixed length-m
interval appears as a full node with probability at most 1/m when
m ≤ N. For its child charges a fixed length-s interval can be a
child with probability at most 1/s. By concavity this proves

    O(n + n ∑_{s a power of two ≤ n} F_s(h_s)/s).               (2)

To obtain (1) directly, take instead a uniformly random priority
order on the n−1 gaps and split each interval at its earliest gap.
A proper interior interval of size m appears with probability
2/(m(m+1)), since its two boundary gaps must precede its m−1
internal gaps. A proper end interval appears with probability 1/m.
Given appearance, the split is uniform among its m−1 gaps.

For each parent, average over its split **before** encoding.
For all interior parents of length m, the sum of their expected
mistake counts is at most

    8n/(m−1) ∑_{s=1}^{m−1} h_s.

Indeed at fixed s each interval of length s occurs at most once
as a left child and once as a right child among those candidate
parents. We can also average the packet bound for each fixed s
separately. Since F_m is increasing and concave on [0,m], a
charge d ≤ 4(x+y) gives F_m(d) ≤ 4(F_m(x)+F_m(y)) for child
losses x,y with x+y ≤ m. Pad each list of losses to n by zeros
before applying Jensen. Thus interior parents together cost at most

    O(n ∑_{m≥2} [log(m+1)/m² + (1/m³) ∑_{s<m} F_m(h_s)]).

Now F_m(h_s) = F_s(h_s) + h_s log₂(m/s), and summing m^(−3)
times 1+log(m/s) over m>s gives O(1/s²) by dyadic grouping.
The root costs O(n), and the two end intervals of each size cost
O(m) each with probability 1/m. This proves (1). For the b_m
variant use d ≤ 4c(A) directly. Including the empty prefix in b
only changes the upper bound by the factor m/(m−1) because all
costs are nonnegative. Jensen and the same appearance probabilities
give the result. A shortest code is no longer than the average
under either random construction.

## 4. If only the balanced recursion is promised

Suppose only the nodes reached by the balanced recursion in
[PREFIX_FORECAST.md](PREFIX_FORECAST.md) obey b ≤ K m^α,
0 < α < 1. Its k = ceil(m^(1−α)) children are consecutive
groups of sizes differing by at most one. We cannot assume arbitrary
subintervals obey the same hypothesis. Nevertheless **the same
promise gives deterministic O(n) comparisons**.

First, at a node of size s the prefix costs start at u and end at v.
Each step changes the cost by exactly 1/2 in absolute value. Since
both endpoints are at most s/2, the sum over the first s prefixes
(lengths 0 to s−1) is at least u²/2 and at least (v−1/2)₊²/2.
Indeed at least floor(2u) steps are available for the initial
descent, or integrate the positive part of u−t/2 with left endpoints.
Read backwards starting at the penultimate prefix for the second
bound. Hence

    h ≤ 1 + 3√(s b) = O(s^((1+α)/2)).

Second, for every consecutive split, h(parent) ≤ h(left)+h(right).
Ranks and sizes add across slices and the sum of the sampled child
ranks is at most the sampled parent rank by diminishing returns.
The difference in h is exactly twice the expected release gap.
This applies recursively to every consecutive union of children.

Represent one k-way split by a binary tree halving the **number of
children**, down to the k original children. At any one intermediate
level the total mistakes are at most four times the sum of the k
original child h values by Section 3 and subadditivity. Child sizes
are Θ(m^α) above a constant base case. Thus the simple packets cost

    O(k + log²(m+1) ∑_{children J} h(J))
      = O(k + m^(1−α(1−α)/2) log²(m+1))

bits for this whole k-way split. Each child is encoded recursively
only once. The exact tree shape needs no separate description.
Divide the bound by m and charge each label along its path. Sizes
at least halve above a fixed base case, so the negative powers
times logarithms give a convergent sum. Finish bounded sizes with
any binary tree. This proves the claim without requiring the
hypothesis on a single extra interval.

## 5. Use on a hidden part of the input

Even one linear-sized subsequence with a linear-length description
suffices for a reduction step. Its identity costs n bits. Use the
code on the restriction, or specify any contraction of other labels
with another n bits. Restrict the menu to code length at most Kn.
There are at most exponentially many lists. Given a correct list
of length at least δn in that menu, [hidden chain](../lower-bounds/HIDDEN_CHAIN.md)
finds a certified chain of expected length at least 3δn/4 for
expected O(n) comparisons by taking its error allowance δn/4.
Then [chain sandwich](../entropy/CHAIN_SANDWICH.md) with probe budget
ceil(12/δ) certifies all but at most δn/4 members of the chain.
Remove those decided in the **original** matroid. The expected
residual size is at most (1−δ/2)n. If this promise can be met on
every minor with fixed constants, exact Las Vegas optimisation is
linear in expectation. The chosen subsequence and contractions
may depend on the hidden order. No such universal existence claim
is made.

For example this route cannot always work with no preparation.
On uniform random orders even an exponential menu has vanishing
probability of containing any correct list of length δn, by the
factorial probability of each list. In the balanced uniform
matroid exact optimisation is still just selection. The main open
issue is how to combine the compression argument with procedures
that discard or decouple labels without finding their order.

## Checks

[Lean](../../LinearMatroid/ForecastCode.lean) proves unique decoding
including a trailing bit stream, the simple packet cost, the
contracted forecast inequality, the pointwise child identity,
and the weighted-search comparison bound from mass halving.
The random-tree analysis, summability, compact subset encoding
and algorithmic reductions are written proofs.

[The compiler](../../scripts/forecast_code.py) tries all orders and minimises
over all binary split trees by dynamic programming. The generated
sorter sees only a comparison callback. Run
`python3 -B scripts/check_forecast_code.py` for exhaustive tests on three
six-label matroids and Vámos with both packet formats. The compiler
is for small experiments only.
