# A constant list of Karger samples for every weight order

Fix a matroid on n labels, a rate 0 < p < 1 and an accuracy
0 < ε < 1/2. Before seeing any comparisons choose k masks Sⱼ.
For dyadic p of fixed denominator we can take a power of two

    k = O_p(ε⁻² log(2/ε))

and include each label in exactly pk masks. Repetitions are allowed.
For rational p use a multiple of its denominator. The list exists by
counting and can be found by exhaustive unweighted search for rational
parameters.

The following guarantee holds simultaneously on every minor of M or
its dual, with **any** forced set B of its labels and **every** strict
weight order. Write X for the remaining optional labels in the minor.
For each row j let

* Fⱼ be the greedy basis on B ∪ (X ∩ Sⱼ),
* Uⱼ consist of labels in X unspanned by strictly cheaper labels of
  that sample, including cheaper forced labels in the span test.

Then

    Σ_{x∈X} | Σⱼ (1[x∈Fⱼ] − p 1[x∈Uⱼ]) | ≤ εkn.             (1)

Thus a uniform row has mean survivor count at most
(E |Fⱼ ∩ X| + εn)/p. Each global winner in B stays in Fⱼ by
restriction, so the numerator is at most |G − B| + εn for global
optimum G on the minor. For B empty this recovers the usual rank
bound with additive slack. Every subset of test labels can be counted
separately, even one chosen after seeing the whole table of outcomes.

The error uses the **original** n. Choose a fresh list on a much
smaller problem for accuracy at that scale. The order is common to
all rows. No distributional assumption on it is needed.

## Why there is no factorial term

Start with an independent Bernoulli(p) bit in each of kn cells.
Fix the minor and B. For every possible tuple of bases and survivor
sets realised by *some* order on *some* array, form a cylinder of
arrays by prescribing just the bits

    bit(j,x) = 1[x∈Fⱼ]     for x∈Uⱼ.

On every array in this cylinder the same witnessing order gives the
same tuple. Indeed scan each row in order. At every optional survivor
the bit is specified. At every other optional position both bit values
leave the greedy prefix basis unchanged. Forced labels take their
usual deterministic step. This is the [filter interval](FILTER_LAW.md)
viewed across many orders.

**Overlap bound.** At any fixed array the number of cylinders containing
it, counting once per tuple, is at most

    M₀ = (k+1)^n binom(kn+n,n).

First record how many of the k bases contain each label. These n
counts recover the entire tuple of bases at that array. Use any
witnessing order for the first tuple as distinct integer costs.
A second tuple with the same counts has the same total cost. In each
fixed restriction its basis costs at least as much as the first, with
equality only for that unique minimum basis. This forces equality
row by row.

Now all the queries are fixed. A basis label survives if optional,
as does any label outside the span of the basis. For every spanned
outsider x use the fundamental circuit in Fⱼ ∪ {x}, **including x**.
It fails the test exactly when x is the most expensive circuit label,
since the greedy basis spans every sampled prefix. A loop gives a
singleton query. Across these at most kn queries record just the
number of times each label is the maximum. The counts again recover
the entire answer tuple by the same uniqueness argument, maximising
instead of minimising. This gives the second factor by stars and bars.

## Change the coin probabilities

Fix signs tₓ in {−1,1}. In the tilted product law, multiply the
odds in column x by exp(λtₓ). On any cylinder let d be the sum
of tₓ(bit(j,x)−p) over prescribed cells. Then

    Pr_tilt(cylinder) / Pr_original(cylinder)
        ≥ exp(λd − λ²kn/8).

Free bits integrate to one. On prescribed bits this follows by
Taylor expansion of log(1−p+p exp(z)) at zero, whose derivative
there is p and whose second derivative is a Bernoulli variance ≤ 1/4.
Take λ = 4ε. Every cylinder with d > εkn gains a factor of at
least exp(2ε²kn). Their tilted masses sum to at most M₀ by overlap.
So the original probability that **any** order violates this signed
bound is at most M₀ exp(−2ε²kn).

Take a union over 2^n signs and at most 2 · 4^n choices of orientation
and label roles (contracted, deleted, forced or optional). Maximising
over signs gives (1). The probability of exact column counts pk is
at least (k+1)^(-n) since pk is a binomial mode and columns are
independent. The union bound is smaller than this for the stated
choice of k with a sufficiently large constant, using
binom(kn+n,n) ≤ (e(k+1))^n. Hence there is a balanced good array.

For n ≥ 2/ε² we can also multiply the signs by arbitrary row signs
at an extra union factor 2^k. This bounds the mean **absolute** row
discrepancy on any common test subset by εn (average two column
sign vectors to zero out ignored columns). At n=1 that stronger
guarantee would fail for p=1/2 and ε < 1/2.

## What this buys in recursive repair

Use [three-child repair](../repair/PREDICT.md) with inner rate **1/4**,
outer rate 1/16, and ε = 1/2048. For a parent of rank r ≤ n/2,
let B be a rank-sized prediction missing h ≤ n/96 winners. Pick
two independent uniform indices from the parent lists. The inner list
works on the reversed dual of the restriction to A = B ∪ S, where
S is the outer sample of outsiders. That minor is determined before
the inner index is drawn. Put s = E|S| = (n−r)/16.

* The inner sample has mean size (r+s)/4.
* The inner survivors have mean size at most 4(s+h)+4εn because
  r(A) ≥ r−h.
* The last request has mean size at most r+16h+16εn by (1).

Together this is at most 97n/128 + 20h + 20εn ≤ 63n/64.
The same accounting allows expected h ≤ n/96 with fresh indices
after prediction. Correctness holds separately for every pair of masks.

With the [deterministic predictor](../general/FUTURE_TREES.md), a single
fresh pair of indices can even serve every call at a given recursion
depth. For a fixed input the mathematical child instances depend only
on ancestor indices and unique exact answers. They are independent of
the coins used to compute those answers. Choose local lists canonically,
ignore incidental comparisons from other calls and reveal indices by
depth for the analysis, regardless of execution order. Expected volume
at depth d is at most n(63/64)^d. Switch to the [deterministic exact
solver](../general/GAP_FORECAST.md) at depth O(1 + log log log n),
chosen to make (63/64)^d times its O(1 + log log n) rate bounded.
This costs O(n) expected comparisons on the frontier. Thus only
O(1 + log log log n) fair bits for **choosing recursive samples** are
needed at the existing expected comparison rate (logs capped below
at one).

Randomised set maxima inside filters still use their own coins.
Trying every index recursively would multiply child volume. The list
does not identify a cheap branch before solving it, and it leaves the
cost of predicting B untouched.

[Lean](../../LinearMatroid/FilterPortfolio.lean) checks the finite
change-of-measure summation for integer-scaled bounds and the child
volume inequality. The cylinder count, exponential estimates and
recursion argument are written proofs.
