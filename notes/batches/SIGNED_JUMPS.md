# Repairing signed errors once for a whole tree

[Legal drops](IDEAL_DROPS.md) suffice for the same bound, even when
the function is defined only on ideals of a known precedence order.

[Sparse packet repair](SPARSE_PACKETS.md) gives expected linear
comparisons for bounded marginal drops if at most n/(1+log* n)^(1+ε)
coordinates are wrong on each compatible order, for any fixed ε > 0.
The errors may have arbitrary sizes and signs.

Let f be a known submodular function on n keys. We want its greedy
increments Δf in a hidden strict order. Let D ≥ 1 bound the number of
strict decreases of each key's marginal on any chain avoiding that key.
Put H = 1 + log* n.

**Theorem (written proof).** On every order the expected comparison
cost is

    O(n H log₂(2HD) log₂(2D)).

This gives the [ordinary matroid rate](../general/FUTURE_TREES.md)
for bounded D, including batches with unbounded multiplicities. It
improves the second logarithm in [level-by-level merging](DROP_MERGE.md)
from log₂(2HD) to log₂(2D). Structural computation is free.

Here is the useful intermediate result. Suppose all orders still
possible after some comparisons have greedy answers differing from a
public prediction y in at most r coordinates each. The coordinates can
depend on the order. The errors can have arbitrary sizes and signs.
For small enough constant r/n, **one repair reduces exact solution to
smaller instances with less than half the total number of keys** at
expected O(n log₂(2D)) additional comparisons. The smaller instances
have drop bound at most 128D.

Why require accuracy on every remaining order? Sampling changes the
order in which we evaluate some increments. We need the guarantee on
those other orders too. A crossing cover supplies exactly this guarantee.

## 1. Test one key inside a packet

Write P for the public order constraints, closed transitively. Work
with normalised monotone f, adding a known modular term to f and y if
necessary. Sample keys independently at rate p. Denote the sample by S.
For each x let Tₓ be its strict P-predecessors and write ↓x = Tₓ+x.
Put

    Aₓ = union of ↓s over sampled s strictly earlier than x,
    Uₓ = f(Aₓ ∪ ↓x) − f(Aₓ ∪ Tₓ).

Both sets in the difference are ideals. We have Uₓ ≥ Δfₓ by
diminishing returns. Mark x when Uₓ > yₓ. All positive errors are
marked.

For sampled x the sets ↓x minus Aₓ are disjoint packets. In sample
order, expand each packet in a legal order ending with its own x.
This is possible since the cumulative unions are ideals and all
other members precede x. Finish with the remaining keys in legal
order. Each sampled x has increment Uₓ in this **one** extension.
Hence at most r sampled keys are marked. Moreover, Uₓ and the set
↓x minus Aₓ are independent of x's own coin. Therefore

    E #marks ≤ r/p,       E Σₓ |↓x minus Aₓ| ≤ n/p.             (1)

The second estimate pays for testing even very large predecessor sets.
Using the total error of a packet as a test would allow cancellation.

## 2. Learn every U without sorting the sample

Assign each member of ↓S to its earliest sampled successor, allowing
itself, by one [set minima batch](../../THEORY.md#verification-and-sampling).
This identifies the sampled packets without learning their order.
For I ⊆ S write B(I) for the union of its packets. Recursively solve
the greedy problem for g(I) = f(B(I)) in sample order. The
[packet lemma](DROP_MERGE.md#1-two-facts-about-whole-keys) allows
splitting packets into pieces of at most b keys ordered consecutively
by public tie breaks, then summing their increments. This costs one
subproblem of size at most |S| + n/b and drop bound bD.

Call I tight if g(I) equals the sum of its returned increments.
The increments give a modular lower bound by diminishing returns.
Thus tight sets are closed under union and intersection, and g is
modular on them. They contain every sample prefix.

For forbidden columns Y ⊆ S let I(Y) be the largest tight set avoiding
Y, the union of all such sets. Put L(Y) = B(I(Y)). This map reverses
inclusion, and

    L(Y ∪ Z) = L(Y) ∩ L(Z),       L(Y ∩ Z) ⊇ L(Y) ∪ L(Z).

The first identity uses disjoint packets. For each fixed T the function

    q_T(Y) = f(L(Y) ∪ T) − f(L(Y))

is **monotone submodular**. Indeed the gain of adding T decreases
with the background by monotonicity and submodularity. On two
backgrounds L(Y), L(Z), the gain satisfies the submodular inequality
because f with T added is submodular and the subtracted f is modular
on these backgrounds. Enlarging the union background to L(Y ∩ Z)
can only decrease its gain. This proves the claim.

For each x permanently forbid x if sampled, i.e. evaluate q on
Y ∪ ({x} ∩ S). Take Y to be all sampled columns strictly later than x.
The complement of the forbidden set is a true prefix, hence tight.
Thus L is precisely Aₓ. Take two rows per centre x with T = ↓x and
T = Tₓ. Their values differ by Uₓ.

Use [one-sided closure spanning](CLOSURE_SPAN.md#first-solve-the-one-sided-problem)
with the zero-gain closure of each row. A spanning subset gives
the exact row value. The two sides can share labels by public tie
breaking, placing the column first so it is never strictly later
than its own centre. The cost depends only on strict increases along
chains of subsets of **true later columns**. All backgrounds on such
a chain contain Aₓ. Discard T ∩ Aₓ from T and expand the remaining
gain in a fixed order. Each summand changes at most D+1 times along
the nested backgrounds, allowing one change for the key's own
presence, where its contribution is zero. Thus total legal length
is at most

    2(D+1) Σₓ |↓x minus Aₓ|.

By (1) and concavity the expected cost is O(n log₂(2+D/p)).
This step uses the sampled greedy vector only through its tight sets.
In particular we never ask for the identity of every earlier packet.

## 3. From two filters to exact repair

Repeat in reverse order with reversed P, function f(E−A)−f(E) and
prediction −y. Add a modular shift as needed. This negates the errors
and preserves the drop bound. Let J be the union of the two mark sets.
Every key outside J has its predicted increment on **every extension
of the final comparison transcript**. Indeed fix all coins. Such an
extension replays the same comparisons, packet assignments, recursive
answers and marks. Both tests are sound on that extension.

Keep the actual order of J abstractly fixed. Move every other key to
just before its earliest successor in J under the final constraints,
or to the end if none. Use a public topological order inside each
packet with the active key last. This respects the constraints by
transitivity. The old and new extensions are connected by adjacent
incomparable swaps preserving the J order, for example by moving
successive desired keys left. At each swap a frozen key retains its
predicted increment. The two increments sum to a fixed difference,
so the other increment stays fixed too.

One more set minima batch determines this assignment. Drop the final
frozen suffix, solve on packets split at b, and subtract the frozen
predictions in each packet. This recovers all increments.

Take b = 128, p = 1/b and require r ≤ n/(8b²). Retry each direction
independently with fresh coins if |S| > 4n/b or the marks exceed n/b.
The former can be checked before solving. By (1) each trial fails
with probability at most 1/4 + 1/8. Keep P fixed for the tests and
retain all observed comparisons for the final assignment. Each trial
calls at most 5n/b recursive keys. The final solve calls at most 3n/b.
Thus expected total child size is at most 23n/b, and every child is
strictly smaller. The cost estimates charge entire trials before
conditioning on success.

## 4. One prediction for all levels

First treat grouped matroid ranks. Apply the public traversal of
[combined passes](../repair/HYBRID_PASSES.md) with its parameter M
set to ⌈C D⌉ for a sufficiently large absolute C. Here M controls
accuracy. It need not bound multiplicities. We spell out why the
traversal through the cover estimate still applies.

* Keep the legal [whole-key splits](../general/GROUP_FUTURE.md#1-which-trees-count).
  All node functions are whole-key slices and preserve D. For the
  tree description the fixed lift is a greedy answer on the root.
  For the public aggregate guess the sum of all node functions
  has at most O(HD) drops per key, since a strict drop needs one
  summand to decrease. Use the [drop code](DROP_CODE.md) on both.
  Together with forest depths and trigger headers these descriptions
  still use O(nc) bits for c = ⌈log₂(16HM)⌉. Counts determine the
  canonical bases by public tie minimisation.
* During local replacement the good keys have a public relative order.
  The same code conditioned on that chain costs at most c bits per
  bad key for the counts. All other mask, forest and anchor charges
  are unchanged. Therefore the global first pass and ⌈log₄ M⌉ local
  passes give expected total cover cost E F = O(n/M) by the telescope
  in combined passes. The comparison bill including terminal sorting
  is O(n H c log₂(2M)). Stop before the count-error repair there.

At each public node include the triggers in its cover K and refine
each closed part to put the trigger last as a singleton. The resulting
direct sum of slices consists of the child functions and the fixed
trigger terms. By [the endpoint argument](DROP_MERGE.md#3-merge-a-public-split-exactly)
its greedy vector differs from the node vector on at most
(2D+1)|K| keys for **any order respecting the comparisons**. Outside
K the two endpoint intervals intersect, and each interval can be
nontrivial at only D|K| keys. The entire charge on K is |K|.

Take y from the solved leaves and the fixed triggers. By the triangle
inequality for Hamming distance, applied from the root down on the
same extension, r = (2D+1)F suffices. No common fixing across levels
is required. F is public, so repeat the traversal until the threshold
in Section 3 holds. For large C this costs at most two trials in
expectation by Markov's inequality.

Apply Sections 1–3 once at the root of this traversal. All recursive
calls are again grouped ranks. At generation i the drop bound is at
most b^i D and expected volume at most n(23/b)^i. The per-key bill
is bounded by O(H log₂(2HD) log₂(2D)) times (i+1)². Summing proves
the theorem. Induction on size gives almost sure termination.

For general real submodular functions use the [strict-square reduction](DROP_MERGE.md#5-general-submodular-functions)
once at the outset. Solve the resulting grouped rank and evaluate
the original function on any order giving the recovered vector.

## Checks and scope

[SignedJumps.lean](../../LinearMatroid/SignedJumps.lean) checks
submodularity under the background identities, monotonicity, isolation
and the positive test for natural-valued monotone functions.
[The finite check](../../scripts/check_signed_jumps.py) tests 614,400
rows on four keys, including the own-coin identity and chain bounds.
The population argument, sampling complexity and recursive theorem
are written mathematics.

For ordinary matroids D = 1. The remaining H log₂(2H) is incurred
during prediction. The repair only requires a small constant fraction
of possible errors per extension, with no requirement to locate them
during prediction.
