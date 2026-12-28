# Paying for different parts of a matroid at different resolutions

[Greedy error under submodular minimisation](../adaptive-tests/PROJECTED_VARIATION.md)
never increases when replacing a local table. This gives several
bits per cut with unrelated groupings on different edges, and an
exact comparison bound for unions of overlapping matroids.

[One bit across each cut](../structure/SPLIT_WIDTH.md) charges the smaller of
the connectivity before and after a prefix, maximised over prefixes.
The charges add on a tree and give expected linear comparisons for
bounded width even when ordinary connectivity is unbounded.

A long job need not charge its comparison bound to every slot. More
generally a difficult interaction between blocks can pay according
to how much rank is lost by putting the blocks together. The algorithm
never needs to identify which winners account for the rank loss.

Write H(s) = 1 + log* max(1,s), using base two and stopping at 1.
For c ≥ 1 put

    W(c) = c · 2^(4√log₂ c).

We count weight comparisons only, with public tie breaking and free
unweighted work. Bounds are expected on each fixed order. Examples
of the result below include

* **Interval jobs.** On n slots with feasible unit jobs of window
  lengths ℓᵢ, the exact minimum cost occupied set takes

      O(n + Σᵢ W(H(ℓᵢ)))

  comparisons. The same argument allows arbitrary sets of eligible
  slots of span ℓᵢ with H replaced by L(s) = H(s) log₂²(2H(s)).
* **Any matroid.** Take any tree partition down to singletons. For an
  internal node v with sᵥ leaves let λᵥ be the sum of its children's
  ranks minus its rank, using ranks of the leaf sets. The bound is

      O(n + Σᵥ λᵥ W(L(sᵥ))).

  One may instead take the ranks throughout in the dual. L may be
  replaced by any nondecreasing uniform per-label comparison bound
  for minors of the node restrictions in the chosen orientation.
* Both bounds apply to **all minors**, charging the displayed original
  parameters. Cap by the ordinary solver on the live problem.
  In either sum it suffices that the costs inside W have bounded
  (1+ε)-moment per original label, for any fixed ε > 0.

These are sufficient conditions. The partition estimate alone can
overcharge badly even for selection. For a uniform half-rank matroid
on two equal blocks the entire excess n/2 is at the root. The interval
estimate still leaves a gap for unrestricted long windows.

## The profile theorem

Call Q a quotient of M when r_M − r_Q is nondecreasing under inclusion,
and a lift when r_Q − r_M is. Use the same ground set. At each depth d
starting at zero set

    x_d = floor(d²/4),   c_d = 2^x_d,   Δ_d = x_{d+1} − x_d = floor((d+1)/2).

Supply a quotient **or** lift Q_d of M with absolute rank gap k_d
and an exact expected O(m c_d) solver on every m-label minor of Q_d.
Use a uniform big-O constant. At some finite D use M itself.
Choices at different depths need have no relation. The exact expected
comparison bound is

    O(n + Σ_{d<D} k_d c_d 2^(d + 2Δ_d + 2)).                  (1)

In particular suppose there is a list of costs aᵢ ≥ 1 such that
k_d ≤ #{i : aᵢ > c_d}. Then (1) is O(n + Σᵢ W(aᵢ)). Indeed the
coefficient of k_d at least doubles each step, so through the last
omission d the charge per item is at most c_d 2^(2d+4). Since
d < 2√(1+log₂ aᵢ), this is O(W(aᵢ)). Empty sums cost nothing.
A useful refinement is to use rates A c_d with A ≥ 1. Multiply
the bound by A and divide all ticket costs by A, ignoring costs ≤ A.

### Two child calls, even with changing orientations

In a call on N = (M/C)|U solve the corresponding (Q_d/C)|U.
Every greedy increment in the quotient is an increment in the lift.
The gap on this minor is the change in the original rank difference
from C to C ∪ U, hence at most k_d. In the quotient case the computed
winners F all win in N. Contract them. In the lift case everything
outside F loses in N. Delete it and take the dual on F with the
reverse weight order. Either way we have an exact residual basis
problem R of rank at most k_d with at most m = |U| labels.
The dual case asks for the losers in F.

Sample R at rate p = 2^(−Δ_d−1). Recursively solve the restriction to
the sample, then keep exactly those labels of R not spanned by the
strictly cheaper sample winners. Recursively solve the restriction to
these survivors. This is the [usual filter](../repair/PREDICT.md), with expected
linear comparisons outside the child calls. It retains every winner.
The survivor test for an element is independent of its own coin, since
sample winners span each cheaper prefix of the sample. Sampled survivors
are exactly sample winners, so the expected survivor count is at most
k_d/p. Convert dual requests back to minors of M before recursion,
complementing on return. In particular restricting a dual to a subset
contracts its complement in the primal. No child needs an approximation
of the previous approximation. At D solve directly.

For expected total live volume V_d there are at most 2^d calls and

    V_{d+1} ≤ p V_d + 2^d k_d / p.

Multiply by 2c_{d+1}. This gives

    2c_{d+1} V_{d+1} ≤ c_d V_d + c_d 2^(d+2Δ_d+2) k_d.

Sum and cancel adjacent terms. The sum of all c_d V_d is at most
twice the initial volume plus the gap bill in (1). There is no
independence assumption on the minors encountered.

## Constructing the profiles

**A tree of arbitrary restrictions.** Cut at maximal nodes with
L(sᵥ) ≤ c_d, always allowing singleton leaves. Use the direct sum
of the restrictions to these blocks. This is a lift since a label
raising rank over a prefix still raises it over the prefix in its
own block. The rank gap telescopes to the sum of λᵥ over split nodes.
Give λᵥ copies of cost L(sᵥ) to v. The direct sum and all its minors
separate by block, so [the general bound](../general/FLOOD.md) supplies the
solver. The total number of copies is at most n by telescoping to
the leaves. The proof also works for monotone node-specific solver
rates, allowing different algorithms in different subtrees.

For example, in a balanced binary tree with n a power of two, if
λᵥ ≤ C sᵥ/(1+log₂ sᵥ)^(1+ε) for fixed ε > 0, the result is linear.
At height h the cost divided by n is O(W(L(2^h))/(1+h)^(1+ε)),
summable since W(L(2^h)) = h^o(1). One can permit the same bound
only on the sum at each height. There is no fixed separator bound.

**Jobs.** Fix a tree of consecutive slot blocks. Give each job the
cost of the smallest node containing its entire eligibility set.
At rate c_d keep just those jobs with cost at most c_d. Removing
one job gives a quotient. Add a private slot usable only by that
job, then contract the slot to remove the job or delete the slot
to retain it. Diminishing returns gives the required direction.
Feasibility makes the rank gap exactly the number of jobs removed.
The retained problem separates at the same tree cut as above.

Use H for intervals by [interval releases](RANGE_RELEASE.md), which
handles minors via interval quotas in the dual, and L in general.
A singleton has cost one. For a length-only bound, shift a dyadic
grid uniformly modulo the first power of two ≥ n. Clip cells to the
array and add the whole array as a root. For a fixed job of span ℓ,
the chance of crossing a grid boundary at width b is at most
(ℓ−1)/b. With b₀ the next power of two ≥ ℓ, the smallest containing
node thus has size above 2^j b₀ with probability at most 2^(−j)
(and zero once the width reaches n). The expected ticket cost is
O(W(H(ℓ))) or O(W(L(ℓ))) respectively. Indeed doubling an integer
increases H by at most one, so the ratio of costs through j+2
doublings is polynomial in j+2, uniformly in ℓ. Use linearity or
select the best shift by unweighted search.

One may also drop jobs by other criteria. For instance assign each
job to one eligible point and index the distinct points by popularity.
A job assigned index i can take cost 1+log₂ i by [prefix unions](PREFIX_UNIONS.md).
At rate c all remaining windows meet a set of ≤ 2^c points. This
is a separate profile and can be better for very long windows.

## Two-sided changes, including matrix approximations

There is a version with no quotient promise. Suppose the proxy at
rate c_d = 2^(d(d−1)/2) differs from the answer by at most k_d
membership bits on **every** order. The same bound holds on each
corresponding minor by putting contracted labels first and deleted
labels last in both problems. Use fresh predictions and
[four corners](../repair/SQUARE_REPAIR.md) at each depth with p = 2^(−d−2).
For up to 4^d calls,

    V_{d+1} ≤ 2p V_d + 2 · 4^d k_d / p,
    2c_{d+1} V_{d+1} ≤ c_d V_d + c_d 2^(4d+4) k_d.

So the same ticket theorem holds with W replaced by
c · 2^√(32 log₂ c), since at the last omission d ≤ 1 + √(2 log₂ c)
for ticket cost c. This is the additive version of the
[radius schedule](../adaptive-tests/RADIUS_SCHEDULE.md).

In particular on any field, if a proxy matrix differs by rank t
from the target, take k_d = 2t. The stacked matrix projects onto
both and has rank at most t above each, hence its greedy basis
contains both with at most t extra labels per side. Thus a sequence
of matrix approximations with different rank errors and solver
costs can be combined without ever solving the stacked matrices.
Small pointwise rank error on subsets is [insufficient](RANGE_RELEASE.md#why-not-skip-the-low-bands-by-rounding-the-query).

## Verification

[Lean](../../LinearMatroid/Resolution.lean) checks inclusion and the
absolute gap on minors, the block implication, both scaled volume
steps, telescoping and the one-sided geometric ticket charge.
The sampling argument, algorithms, applications and asymptotics
are written proofs. [The checker](../../scripts/check_resolution.py) exercises
the mixed two-child recursion, including dual restrictions, with
greedy stand-ins for local solvers on 1,000 binary matrices and
1,000 interval instances. It tests correctness, not performance.
