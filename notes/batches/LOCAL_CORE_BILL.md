# Pay for each prediction at its own scale

Take a finite batch of matroids on subsets of the same n keys in
one unknown strict price order. Give each request a reference basis.
Let k be the number of missed winners **in that request**, and put

    b(x) = 1 + log₂ log₂(2+x)
    H(x) = 1 + log* max(2,x)
    L(x) = H(x) log₂²(2H(x)).

**Theorem (written proof).** Recover all minimum bases, unordered,
in expected

    O(n + Σ k b(k) L(k))

comparisons on every input. No error bounds are supplied. All work
other than comparisons is free. Arbitrary forecast sets also work
with symmetric difference in place of k, by choosing a closest basis.

This improves the [uneven charge](BATCH_CORRECTION.md#a-second-bound-for-uneven-error-counts)
of b(k)³ per miss. Keep the [global repeated-key bound](../general/KEY_SEAL.md)
when cheaper. The point here is that adding enormous numbers of
unrelated keys does not raise the rate charged to a small repair.

## A rank subroutine

A batch of ranks r costs O(n + Σ r b(r) L(r)). Use exactly the
[rank dispatch](GROUP_REPORT.md#unordered-batch-bases-with-arbitrary-ranks),
solving the light restrictions by [FLOOD](../general/FLOOD.md). Each continuing
row has O(b(r)) stages with expected light size O(r) and second
moment O(r²). Size z ≤ r² costs O(z L(r)) since L(r²) = O(L(r)).
Above r² use O(z log₂(2+z)) = O(z²/r) for r ≥ 1. Thus the expected
solve cost per stage is O(r L(r)). The retirement and filter bills
are unchanged. Ignore rank zero.

## Two kinds of expense

Use the [path through nested fair samples](../repair/CORE_REPAIR.md#4-follow-one-path-through-nested-samples)
all the way to the empty sample. Share the coin for each label
across requests. In each request thin rows and outsiders, always
freezing absent labels to their reference bits. On return first
release missing rows, then restore missing outsiders. Index steps
by depth j of the larger sample, starting at zero. Each arrow
uses one common polarity across requests.

On a release, keep every sampled losing row and each unsampled row
that would lose if released alone. These s labels form the core.
Contract all other rows and the old winning outsiders. Those
winners persist on release. A row winning when released alone also
persists. In the resulting problem the rank is at most s since the
original rows were a basis. Let d count new winning outsiders.
On restoration do exactly this in the reversed dual. The
[light trials](BATCH_CORRECTION.md#why-the-bill-depends-on-errors)
and [path identity](../repair/CORE_REPAIR.md#4-follow-one-path-through-nested-samples)
give, separately for each original request,

    E s² ≤ 6k²,       d ≤ s,       Σ over both arrows and all depths d = k.

Indeed s counts light heads as well as tails, and each arrow
increases the common number of row losses and outsider wins by d.
Take missing steps as zero. The sum identity is pathwise. No
independence between d and the sizes of any intermediate problems
is assumed.

With m available keys at this level put

    t = floor(j/2),     D = 2^(2^t).

The [sparse maxima](SPARSE_MAXIMA.md) filter costs O(m 2^t + Σ s/D)
by pulling D outside its logarithm. For s ≤ D solve all residuals
together by [squared ranks](BATCH_BASES.md), costing
O(m 2^t + Σ s²/D²) by pulling D² outside. Skip empty cores.
In particular the latter summand is at most one per nonempty core.

For s > D run the [independent core recursion](../repair/CORE_REPAIR.md#3-releasing-an-independent-set-recursively)
for t levels. Batch corresponding nodes across requests, using fresh
coins. Solve core restrictions separately. Each node filters its
independent core on release by sparse maxima, then recurses on the
remaining core and outside. The two calls partition the outside wins
because the first call's outside winners are contracted in the second.
At the leaves use the rank subroutine above in one batch per leaf
position. Different positions may depend on earlier answers.

Here are the details of the bill conditional on the residuals.
Every descendant rank is at most s by minor monotonicity, and core
sizes never exceed s. At internal levels, deleting core losers and
contracting fixed winners leaves all remaining decisions unchanged.
If u_i is the expected total core size at level i for one request,
then u_0 = s and u_(i+1) ≤ u_i/2 + 2d. The sampled half is the first
child. The second keeps at most twice the number of outside wins
in expectation by the dual filter, since the independent core loses
at most that many members to outside winners before doubling.
Thus internal core sizes sum to O(s + td) and total expected leaf
rank is at most s/2^t + 5d. The common key term costs O(2^t m)
including the internal filters. Beyond that, each large core costs

    O(L(s) [s + td + b(s)(s/2^t + d)]).                     (1)

In particular the full leaf rate multiplies **new** wins and a
discounted core. Paying that rate on s at every step would lose
another double logarithm.

## Summation

The common terms sum to O(n) since E m ≤ n/2^j. Fix one k ≥ 1.
The outer filters' s/D terms sum to O(k). Call a depth early if
D < (2k)^4. There are O(b(k)) early depths, with t = O(b(k)).
The small-core terms cost at most one each there.

* At early depths with s ≤ (2k)², replace L(s), b(s) in (1) by
  constant multiples of L(k), b(k). The s terms use E s = O(k)
  and Σ 2^(−t) ≤ 4. For the d terms use the pathwise total k.
  This costs O(k b(k) L(k)).
* For any large core, t ≤ b(s) and b(s)L(s) = O(√s), so (1)
  is O(s^(3/2)). Above (2k)² this is O(s²/k), hence O(k)
  in expectation per early depth.
* At late depths large cores cost O(s²/√D), which also covers
  the small-core charge. The expected sum is O(1) since D starts
  at least (2k)^4 and squares every two levels.

When k is zero every core is empty. This completes the proof.

## Caps and certified mistakes

One can also request the [capped output](CAPPED_BATCH.md), including
the two lists of certified mistakes, with the same bound replacing
each k by u = min(k,t₀+1) for that request's cap t₀. This is a
separate algorithm from the squared-cap bound. It does not need u.

On ascent propagate sampled overflow immediately. Otherwise do the
two arrows above and check the cap. Keep the first overflowing
answer and use the two rank-(t₀+1) completions of CAPPED_BATCH
at the root, this time with the rank subroutine. They cost within
the claimed bound. For k ≤ t₀ all earlier reasoning applies.

For k > t₀ let qⱼ be the actual miss count at depth j, and Iⱼ
indicate that the sampled child did not overflow. Set unused bills
to zero. Light tails can greatly exceed qⱼ, and Iⱼ can depend on
the same coins. Use a fourth moment before gating.

Conditional on the current instance with q = qⱼ ≥ 1, the waiting
time for q fair heads dominates s and has fourth moment O(q⁴)
by convexity applied to the average of q geometric waits. The
[quarter-coin argument](CAPPED_BATCH.md#why-a-false-negative-is-affordable)
gives Pr[Iⱼ = 1] ≤ Pr[T > q] for T the wait for u quarter-coin
heads, with E T⁴ = O(u⁴) in just the same way. Cauchy–Schwarz
therefore gives E[Iⱼ s²] = O(u²), including the trivial q = 0
case. This handles every size term with u in place of k.

For gains we only need the early depths. The executed arrows
there have total gain at most the largest executed qⱼ there,
by telescoping. This maximum is bounded by

    8u + Σ early j Iⱼ qⱼ 1[qⱼ > 8u].

For q > 8u the binomial lower tail at u−1 is at most exp(−q/32)
by the multiplicative Chernoff bound. Thus the expectation of
each excess summand is O(1), and the maximum has expectation
O(u + b(u)) = O(u). No conditioning on the depth of first
overflow is needed. This proves the capped version.

## Consequence for ordered layouts

In [cut load](../cuts/CUT_LOAD.md) replace b(s)³ by b(s)L(s) for the two
external-list batches. In the [release range hierarchy](../layouts/RELEASE_RANGE.md)
the result for gap ranges w becomes

    O(n + Σᵢ b(wᵢ) L(wᵢ)),

where the sum has **one term per gap**, with no multiplier w.
Indeed at spacing m_j = 2^(2^(2^j)) the endpoint work per charged
label is O(L(m_(j+1))) = O(L(m_j)), and the batch rate is at most
O(2^j L(m_j)). Each gap pays this times O(min(1,w/m_j)) in
expectation. Up through the first spacing greater than w the sum
is geometric or smaller going backwards. The remaining tail is
bounded by a constant times that last rate since consecutive L
ratios are bounded and spacing ratios diverge. Zero ranges pay
nothing. These ranges maximise over releases. An estimate using
only the final layout deficits would be stronger.

[Lean](../../LinearMatroid/LocalCoreBill.lean) checks the finite core
and leaf charge, and the gain budget on any selected steps,
using [the core recurrence](../../LinearMatroid/CoreRepair.lean).
The algorithm, probability and asymptotic estimates are written proofs.
