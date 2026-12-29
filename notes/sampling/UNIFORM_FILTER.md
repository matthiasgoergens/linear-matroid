# One deterministic sample for every surviving order

[Thresholded filters](../sampling/STAR_FILTER.md) give deterministic linear comparisons for fixed parameters when both the circuit sum and its dual are excluded.

**Theorem (written proof).** Let Dₜ be the direct sum of t parallel
pairs, t ≥ 1. On every n-element matroid excluding Dₜ as a minor,
an exact minimum basis takes

    O(n log₂(2t))

**deterministic worst-case weight comparisons**. In particular this
is linear for fixed t, without field, line length or staircase
restrictions. Ties are broken by ID. Unweighted searches here can
be exponential.

The [price argument](../prices/PRICE_CHAIN.md) achieved this rate
in expectation. Here we derandomise both sampling and the filter.
Choose the sample **after** making some comparisons. One sample
then works for every completion, even an adversarial one. The trick
is counting the sets it must hit without paying for the orders of
their thresholds.

## 1. What the filter must avoid

For any basis F, let w(x) be the heaviest member of the fundamental
support of a nonloop x outside F, meaning the members of F
exchangeable for x. Put

    Z_F = {nonloop x outside F : x < w(x)}.

Use strict cheap-first order. If F is optimal on a spanning sample A,
Z_F misses A. Every x outside F and Z_F loses globally since its
whole support precedes it (loops lose too). A recursive solve on
F ∪ Z_F suffices. The problem is to ensure Z_F is small **before
we know F**.

Here are two costs for describing the maxima, even for nonoptimal F.

* Specify F in log₂ binom(n,r) bits up to rounding. For fixed F
  the vector counting how often each basis label is w(x) determines
  the assignment. Any other assignment to allowed partners with
  these counts would have the same total sum of selected positions,
  whereas the true one uniquely maximises it. There are at most
  binom(n,r) vectors by weak compositions of at most n−r into r parts.
* Given the assignment, impose that all other support members
  precede each selected maximum. Among the distinct maxima this
  poset has width less than t. In an antichain choose a witnessing
  outsider for each maximum. Its support meets the antichain in
  exactly that maximum. Contract F outside the antichain and keep
  the chosen pairs, obtaining independent parallel pairs. See
  [the rank proof](../../LinearMatroid/PriceChain.lean). Thus the
  maxima order has at most t^r choices by repeatedly choosing a
  minimal element. Their absolute positions cost at most n more
  bits by a mask.

## 2. Make simultaneous one-sided approximations

For all choices above forecast for each outsider x the absolute
position of w(x). Use dummy forecasts elsewhere. This is a menu
of log size O(n + r log₂ t). Build a sorted chain C by the
[forecast insertion algorithm](../prices/PRICE_CHAIN.md#1-insert-only-at-forecast-slots).
For every completion and every F, except on at most n/64 labels,
an omitted x in Z_F has a chain member c with x < c ≤ w(x).
Indeed differing insertion and forecast slots supply such a
separator. Choose the probe depth in that lemma large enough,
O(log₂(2t)), including the binary tree allowance.

Also apply the [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma)
to the final chain. Forecast the last chain member at or before
w(x), blank if none. The same menu plus an n-bit mask of chain
positions suffices. At the same asymptotic depth at most n/64
forecasts are unresolved for each record. These two stages cost
O(n log₂(2t)) comparisons. Both guarantees are simultaneous
because every true completion has its own record in each menu.

Define U(x) to be the first member of C publicly known to be
at least x, including x itself, or infinity if absent. This uses
only the comparison transcript. Form the conceptual core

    K_F = {nonloop x outside F : U(x) ≤ w(x)}.

We have K_F ⊆ Z_F and |Z_F − K_F| ≤ n/32. For the inclusion,
w(x) and x are distinct. For the loss bound, a retained x in Z_F
is covered automatically. For an omitted one outside the exceptions
there is a separator, so the last chain member through w(x) is
dearer than x and the row probe certifies that inequality.

## 3. Forget the maxima order before choosing the sample

The transcript determines a family containing **every** such K_F
over all bases and completions. Enumerate F and the assignment
from its counts. Group outsiders by w(x). Within each group,
put them in increasing order of the **public** U(x), breaking
ties arbitrarily. The core takes a prefix in each group, even if
the maximum itself is absent from C. Guess only the lengths.
Their sum is at most n−r, giving at most binom(n,r) choices.
Allowing unnecessary sets is harmless. Thus the family size is at most

    binom(n,r)^3.

The factor t^r has disappeared. The public order for these prefixes
need not be the true order of the outsiders.

Suppose 0 < r ≤ n/65536. Take floor(n/8) draws with replacement
and consider any listed set of size at least n/8. Its miss
probability is at most exp(−floor(n/8)/8) ≤ exp(−n/128).
The natural log of the family size is at most

    3r ln(en/r) ≤ 3n(1+16 ln 2)/65536 < n/128.

By the union bound a hitting set of at most n/8 labels exists.
Find one by unweighted enumeration and adjoin any basis to form A.
No random bits are used in the algorithm.

For **every** completion, the optimal F of A has K_F disjoint
from A. Hence |K_F| < n/8 and |Z_F| < 5n/32.

## 4. Pay for the filter and the recursion

Given F, find the maxima of its supports **in joint sorted order**.
Apply the [sorted union theorem](../general/SPAN_FORECAST.md#shared-keys-and-several-queries)
in reverse order to the rank-one matroid on each support, using
loops elsewhere. The list of distinct maxima has a code of length
O(n + r log₂ t) by Section 1. Its order determines each support
maximum since the list includes it. Compare x to its maximum once
to recover Z_F. This is a deterministic filter.

Use two kinds of calls, returning directly at size zero. A low-rank
call of size n, with r ≤ n/65536, returns immediately at rank zero.
Otherwise use Sections 1–3, call the general solver on A, filter,
then call it on F ∪ Z_F. Total general child size is at most

    n/8 + r + r + 5n/32 < n/3.

A general call first dualises and reverses if necessary so r ≤ n/2.
Use the price preparation of [PRICE_CHAIN §§1–4](../prices/PRICE_CHAIN.md)
with error allowance n/(4·65536). It gives more than a prediction.
Take any completion of its transcript and let H be its greedy basis.
For this completion every fundamental exchange at H is publicly
certified forward except for edges incident to a set Z of at most
n/(4·65536) labels. Indeed the two exceptional sets in that proof
cover all uncertified edges. Compute H and such a cover by unweighted
search. No identification of the actual optimum is involved.

Write R = H ∩ Z, Y = Z − H, B = H − R, X = E − (H ∪ Y).
Delete Y temporarily. Every b in B wins in this deletion.
All remaining outsiders exchangeable for b are known dearer,
so b is the cheapest element of its fundamental cocircuit there.
Contract B and solve on R ∪ X, of rank |R|. If its size is at least
n/4 this is a low-rank call. If smaller, skip the solve and just
retain all of R ∪ X. In the solve case every loser remains a loser
when Y is restored, by diminishing returns. Retain B, Y and the
local winners, with **no** commitment that B stays in the answer.
In either case make one general call on the retained restriction.

* With a low-rank call the final size is at most r + |Y| ≤ 9n/16.
* Without one it is at most r + |Y| + n/4 ≤ 13n/16.

Count a general call at weight n and a low-rank call at weight 3n/8.
In the former case child weight is at most 15n/16, in the latter
at most 13n/16. For low-rank parents it is at most 8/9 of their
weight. Every call pays at most a constant times its weight times
log₂(2t). All minors and duals still exclude Dₜ, which is self-dual.
Summing the geometric series proves the theorem.

## What survives for arbitrary matroids?

The prefix count and hitting argument of Section 3 have **no**
excluded-minor hypothesis. At low rank it is enough to prepare a
public ordering of outsiders in each maximum group, simultaneously
over all hypothetical bases and their maximum assignments, such
that group prefixes contained in Z_F miss at most n/32 members in
total. Only the prefixes need exist for the realised order. The
hitting set then works on the whole transcript. A general filter
can use randomised set maxima if expected comparisons suffice.

The unsolved issue for this route is preparing those group orders
cheaply when the distinct maxima have many possible orders. For
the full-rank step the same price preparation also has to provide
a small cover. Independent pair components already make a global
ordering expensive. They can have trivial local orders.

## Checks and scope

The sample can be chosen greedily. While any large masks remain,
some element hits at least an eighth of them by averaging. After
k = floor(n/8) choices the count is bounded by (7/8)^k times the
original count, strictly below one by Section 3.

[Lean](../../LinearMatroid/UniformFilter.lean) verifies that hitting
argument given the population inequality, the public prefix decoder,
the certificate inequalities and both volume estimates. The
[existing price lemmas](../../LinearMatroid/PriceChain.lean) include
the parallel-pair minor calculation. The envelope count, composition
of comparison routines and end-to-end theorem remain written proofs.

The [checker](../../scripts/check_uniform_filter.py) enumerates
labelled matroids through four labels, every basis, strict order and
chain subset. It checks that the counts recover the actual assignment
and that the prefix rule works when all chain tests are available.
It does not simulate the price probe budget or large low-rank calls.
