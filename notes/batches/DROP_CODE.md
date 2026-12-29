# Count the drops, forget the prices

[Omitting a chain from the comparison cost](FREE_CHAIN.md) extends
the chain discount below to exact optimisation.

[Exact merging by marginal drops](DROP_MERGE.md) gives expected
O(n H log₂²(2HD)) comparisons for arbitrary submodular greedy
increments, with H = 1 + log* n and at most D ≥ 1 strict drops
per key along any chain. This avoids a dependence on copy counts.

A marginal can take exponentially many values and yet need only two
bits in a joint description. The trick is to count changes along a
**reconstructed** order. Counting along the hidden order would leave
the decoder without the path it needs.

Let f be a known normalised submodular function on u keys. The hidden
order extends a known partial order P. The answer v gives each key x
its marginal f_x(S) = f(S+x) − f(S) on the set preceding it.
Let ℓ_x be the maximum number of strict decreases of f_x along any
one chain of ideals where x is available (absent, predecessors in).
An arbitrary chain G of P may be declared public, including the
empty chain.

**Theorem.** The number of possible answers is at most

    ∏_{x outside G} (1 + ℓ_x).

In particular the per-key lower bounds on [helper size](COUNT_COVER.md)
always suffice as counter capacities for *describing* the answer.
There is no integrality hypothesis and no dependence on the number
of different transfer amounts. This does not build a helper matroid.

## The decoder

Fix public priorities putting all keys outside G first. Given the
answer, construct an order from left to right. At prefix S take the
first available key in priority order satisfying

    f_x(S) = v_x.                                           (ready)

This always works. Maintain a completion giving v. Its next key is
ready. Any other ready key can slide past all the intervening keys
to go next. Its marginal is nonincreasing along the slide in reverse,
with equal endpoints. Hence every adjacent swap preserves its
increment and, by telescoping, the other increment as well. All
swaps respect P. This proves the invariant.

For each x outside G send the number of strict drops of its marginal
from first availability to placement along **this** order. The
decoder maintains remaining counts. At the current prefix, an
available x outside G is ready exactly when its remaining count is
zero. Take the first such key. If none exists, take the unique
available key of G, which must then be ready. Record its or the
chosen outsider's current marginal. Decrement the counter of each
other previously available outsider whose marginal just dropped.
Newly available keys start with their entire count. Induction
reproduces the encoder's order and every coordinate of v.

[Lean](../../LinearMatroid/DropCode.lean) proves promotion, existence of
this code, the zero test and injectivity after omitting a chain
for natural-valued monotone submodular functions. The inductive
code counts drops directly. The product bound and applications
below are written proofs.

## How much information?

* Pack the counters in mixed radix for at most
  ⌈Σ_{x outside G} log₂(1+ℓ_x)⌉ bits. Alternatively, if their actual
  sum is T and there are b > 0 outsiders, send T self-delimited and
  the composition rank in binom(T+b−1,b−1) possibilities. The decoder
  never needs the identities of the steps causing the T drops.
* On disjoint blocks of size d, give each block successive increments
  d,d−1,…,1 by cardinality. With P empty, each ℓ_x=d−1, and the
  answer sorts every block. The log bound is tight up to O(u)
  additive bits since each block has d! answers.
* Take u=2r and integer M large. Assign a distinct integer a(A) in
  (0,M/2) to each r-set. Take

      f(S) = M min(|S|,r−1) + M min(|S|,r+1) + [|S|=r] a(S),

  with the last term zero off the middle layer. Along every order
  increments are 2M up to position r−1, then M+a(A), M−a(A), then
  zero, with A the middle prefix. At successive context sizes the
  whole ranges are ordered, so diminishing returns holds. Each key
  can see exponentially many middle values but ℓ_x ≤ 3. Here two
  ordinary selections even suffice to recover A and its boundary
  keys by finding positions r and r+1.

By the [joint forest theorem](JOINT_FOREST.md#a-single-submodular-problem)
the expected comparison cost on every order is at most

    O(u log₂(2+log₂(u+1)) + Σ_{x outside G} log₂(1+ℓ_x)).

One can supply a fallback code off the promised order family.
For a batch, apply this to the sum of ranks. An arbitrary number
of simultaneous drops at a key on a single step costs one count.
This improves the description term, leaving the forest overhead.
For an ordinary matroid alone ℓ_x ≤ 1 already.

## Application to repeated keys with unbounded multiplicity

In [key flood](../general/KEY_FLOOD.md), let m groups have at most M occurrences
each, H = 1 + log* m and δ > 0 fixed. Let D be the maximum ℓ_x for
the grouped rank with no order constraints. **The prediction bound
of δMm expected wrong membership bits costs**

    O_δ(m H log₂²(2H))

**expected comparisons whenever D is polynomial in 2H, regardless
of M.** Constants may depend on the polynomial. This is useful for
large balanced groups. For very uneven groups δMm can be vacuous.

Two details make the replacement legitimate.

1. In a pass the good keys have a public relative order. Use them
   as G. Given the bad mask, send only the drop counters of bad
   keys in the hybrid greedy computation. This recovers all win
   counts. Among bases with these counts minimise the sum of the
   public within-group tie indices. The hybrid greedy basis uniquely
   minimises this objective there, since a sufficiently large scaling
   of group positions plus tie indices gives distinct costs and
   the group term is constant. Thus the same exchange graph and
   the same probes are available. Use c = ⌈log₂ max(D+1, C H)⌉
   instead of the multiplicity parameter in the pass analysis.
   The pass budget, bad count recurrence and cover guarantees apply
   unchanged. M still pays for errors.
2. Child calls must retain the drop bound. In the enumeration insist
   that each closed block **without its trigger** is saturated in
   the contraction of the preceding blocks. The hidden plan passes
   this test since the trigger is last within that block. Whole
   block prefixes are saturated by forward crossings. Consequently
   projection onto a block is contraction of all earlier groups
   followed by restriction to that block. Indeed the earlier basis
   spans the earlier groups, and later basis elements are independent
   over the entire prefix through this block, so contracting them
   changes no rank inside. The same argument within the block lets
   us delete the entire trigger when recursing, since its selected
   occurrences are independent over the rest. Restrict to each
   remaining direct summand. Thus each child rank on groups has
   the form f(A ∪ S) − f(A) for fixed whole groups A disjoint from
   the child. Its drop chains lift to parent chains by adjoining A.
   No assertion about arbitrary partial contractions of copies is
   needed.

The original comparison budget still charges probes even to keys
whose counters are zero. In particular this does not remove the
per-level cost for ordinary matroids. A code for the hidden answer
is advice for the population of forecasts, not an oracle for the
readiness test.
