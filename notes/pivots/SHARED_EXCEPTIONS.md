# Pay for the whole refinement with one set of exceptions

[Sparse trigger orders](../prices/SPARSE_CLOCKS.md) allow separate price lists per label and exact optimisation from bounds on small order projections.

Take any order and ordered buckets. Suppose deleting h exceptional
labels would leave the bucket indices nondecreasing. Call the others
ordinary. Start with the original greedy answer. Repeatedly split
current parts into consecutive runs of buckets, using restriction
and contraction as usual. Inside each part use the true order.

**The total number of ordinary membership flips over the entire
tree is at most h.** A label flipping twice costs two. This improves
the [frontier bound](PUBLIC_BUCKETS.md) in a different direction.
Exceptional labels can still oscillate many times.

Between splits one can compare arbitrary labels, guess any batch
of current memberships and force the guesses by contraction and
deletion. Measure each mistake against the local optimum immediately
before forcing. If e mistakes have been made, then

* at most h + e ordinary flips have occurred on surviving labels,
  including spill from forcing, counted when they occur,
* at most 2h + 2e bits of the assembled mask (frozen guesses plus
  current optima) have **ever** differed from the original optimum.

These are pathwise, for arbitrary choices of operations. The algorithm
need not identify the exceptions. In the second assertion all frozen
guesses are covered, even when made at different depths.

## A coin on each exceptional label

In the true order write x → y when x is earlier but has a strictly
later bucket. This relation is transitive. No arrow has two ordinary
endpoints. Classify an exceptional label as a sender if it has an
arrow to an ordinary label, otherwise as a receiver. Keep this
classification fixed even when labels are removed.

An exceptional sender holds one coin while it wins. An exceptional
receiver holds one coin while it loses. Ordinary labels hold none.

At a split pair off the labels losing membership with those gaining
it by the [inversion matching](../exchanges/INVERSION_MATCH.md) in
the current minor. Every pair transfers a win along an arrow x → y,
since the split is stable. The matching is disjoint, so process it
one pair at a time.

* If y is ordinary, x is a sender and spends a coin.
* If x is ordinary, y is a receiver by transitivity, and spends a coin.
* Between exceptions a receiver cannot send to a sender, again by
  transitivity. The other three combinations leave the coin count
  unchanged or decrease it.

Retiring a guessed label never adds a coin. A spill flip either
counts one ordinary flip or adds at most one coin. There are at
most e spills by [batch forcing](../prediction/BATCH_SPILL.md).
Thus the remaining bank plus the cumulative ordinary flips is at
most h + e. Add the h exceptional identities and at most e wrong
ordinary guesses to cover every label ever wrong. For sharpness
without guesses, reverse h disjoint parallel pairs across one cut,
declaring one end of each exceptional.

The argument only needs a **transitive cover of the transfers**.
On a completed run choose any inversion matching per split and take
the transitive closure of their union. One may take h to be the
minimum vertex cover size of this closure, even for other adaptive
splits. There is no requirement to cover irrelevant inversions.
Covering just the individual arrows would miss paths entering
and leaving an exception. This version is a criterion on the run,
not a comparison procedure to find h.

## Simultaneous cleanup under a hard law

Take the [public bucket prior](PUBLIC_BUCKETS.md) and its fixed
partition. At every step keep the actual posterior given the whole
transcript. Use the original membership vector G throughout for
the variance W, even on retired labels. Use the current minors for
scoring guesses. After any refinement or outside experiment, run
a policy of comparisons and batch fixings maximising

    E q + (W − E W_after)/1000 − 13 E comparisons/R − 48 E e.

Here q counts new guesses. Do not refine during this call. The empty
policy is available. There are finitely many policies after pruning
repeated questions and requiring nonempty batches. At every reached
positive-mass leaf of the call, **every** such continuation satisfies

    E q + (W − E W_after)/1000 ≤ 13 E comparisons/R + 48 E e.     (1)

Otherwise append the profitable continuation. This applies in
particular to any one remaining part, even using comparisons outside
it. An exact solver for m current bits costs at least Rm/13 there.
Each live local bit has minority probability at least 1/48. A pure
experiment moves the original marginals in expected squared norm
by at most 13000 times its expected comparison cost divided by R.
The movement assertion concerns G, which need not equal the local
answer. The guarantees are conditional at each cleaned transcript.

Allow any finite sequence of such calls. Write P for the expected
number of outside comparisons and c for expected comparisons inside
calls divided by R. Below q,e,h denote expected totals, with h the
one exception count on the actual input. We claim

    q + c + e ≤ 64 (h + P/R).                                   (2)

Indeed conditioning outside the calls cannot increase W on average.
So their summed expected drops are at most 1000(c + P/R) by the
original record bound. Nonnegative payoff gives

    12c + 48e ≤ q + P/R.

All the guesses together form one partial report on the original
problem, with at most 2h + 2e expected errors by the coin argument.
The [partial report inequality](PUBLIC_BUCKETS.md#charge-for-improving-order-advice)
therefore gives

    0.1735 q ≤ c + P/R + 2.001 (2h + 2e).

Combining proves (2). In fact the same bill works on the ordinary
[local record](../prediction/LOCAL_RECORD.md) with h measured by
the transitive closure above. Only the two original record charges
are needed. The procedure never observes G or the local errors.

In particular we can descend through **every level** of the public
partition with linear expected comparisons and O(n/R) expected
retirements, restoring (1) at each stage, since E h = O(n/R).
For example, a child has no nonempty direct summand that can be
solved at a worst-case exact rate below R/13 after its cleanup.
At the end, almost all labels in expectation are still live in
parts of size at most ceiling(n/k). This gives local hardness for
the actual posterior on the edited minors. It does not assert that
unmodified children attain the original extremal value.

What prevents indefinite recursion? The public partition theorem
needs an extremum that also penalises uncertainty about bucket order.
Equation (1) alone does not give that extremum inside each new part.
To continue it would suffice to find refinements whose additional
transfers keep the transitive cover small. If one reached singleton
parts and cleaned them all, q would equal n, contradicting (2) for
h + P/R = o(n). This is one concrete target for the general problem.

[Lean](../../LinearMatroid/SharedExceptions.lean) constructs the
transitive relation from buckets, checks a matched greedy transfer,
proves the coin inequality and telescopes arbitrary serialised
transfers, retirements and spills. It also checks (2) from the two
scalar charges. The passage from matched sets to a serialisation
and the probabilistic policy argument are written proofs.
