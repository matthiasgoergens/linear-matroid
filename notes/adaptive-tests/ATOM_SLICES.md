# A single price budget for many contractions

The [constraint sampler](ATOM_PILOT.md) assumes each visible block's
cost vanishes at empty visible input. Contract just part of a block
and this need no longer hold. Subtracting the new empty-input table
could break submodularity. Here is a way to pay for all the resulting
minors together without subtracting that table.

**Theorem.** Take a rank presented as in the sample lemma with block
size at most b. Specify a chain of subsets of its ground set. In any
collection of disjoint intervals [A,D] along the chain (endpoints
may coincide), solve the minor contracting A and restricting to D−A.
Give each interval any internal weight order. Concatenate these
orders, filling in gaps arbitrarily subject to the chain endpoints
of the requested intervals. If m live elements occur in total, all
answers together take expected

    O_b(m + P(m) W)

comparisons, where P(m) = (1 + log* m) log₂³(2 + 2 log* m) and W
is the price norm of **one** support for that concatenated order.
No internal order of the gaps, optimal basis or support is supplied.
Take m ≥ 1 and count only comparisons. The result includes arbitrary
single minors and arbitrary interleavings inside each requested
piece. First choosing endpoints by comparisons is fine, charging
that preparation separately.

The same price budget works with a surrogate. If its full greedy
answer on the concatenated order differs from the true one by k
membership bits, the bound becomes O_b(m + P(m)(W+k)) by repairing
the direct sum of the true minors. Indeed in either matroid the
answers on the live pieces are the restrictions of that matroid's
full greedy answer. In particular a bound uniform over orders
survives all such choices with **no factor for the number of pieces**.
This does not cover overlapping intervals or unrelated contractions.

## Pin the hidden bits

Write s and t for the greatest hidden minimisers at A and D. For
every A ⊆ X ⊆ D its greatest minimiser lies between them, by
intersection and union. Restrict the hidden states to that interval,
so only j in t−s vary. Express the new state as s ∪ z for z ⊆ t−s.
These sets of free coordinates are disjoint across the slices.

For a term with no live labels fix its visible input to the one at
A and subtract its value there at s. It is now a hidden term,
normalised at z empty. Restrict its old signed support to t−s.
The support inequality follows by subtracting equality at (A,s).
In particular this applies to every originally hidden term.

## Keep a private basis of dummies

For a block meeting D−A, let C be the block's old labels in A.
Write F for its local term. At hidden state s, the matroid rank
F(·,s) on C has a basis J, found without weight comparisons.
Use copies of J as public dummy labels preceding every live label.
Keep the original term F on dummies and live labels, at s ∪ z.
The dummy copies are local to this slice.

For any live input Y and z ⊆ t−s,

    F(J ∪ Y,s ∪ z) = F(C ∪ Y,s ∪ z).

Indeed the omitted elements were spanned at (J,s), and all their
marginals stay zero. Thus the minimum with all dummies present
reproduces the original rank at A plus the live input, up to the
fixed normalisation. Contracting the dummies gives the exact slice.
The number of augmented labels per slice is at most b times its
live size.

**Why the very same prices work.** Write a for the old signed
support of this block and G for the full greedy basis. For any
I ⊆ J, submodularity at (C,s) and (I ∪ Y,s ∪ z) gives

    F(I ∪ Y,s ∪ z)
      ≥ F(C ∪ Y,s ∪ z) − F(C,s) + F(I,s)
      ≥ |Y ∩ G| + a(z) + |I|.

The last step subtracts the tight support at (C,s), and uses
independence of I. This is the required local lower support with
all dummies counted as winners. At every slice prefix including
all dummies these bounds are tight at a common state by the
original prefix equalities. For a partial dummy prefix alone
they are tight at z empty. Consequently the claimed winner bits
are indeed the augmented greedy answer. All supports are still
balanced since we restricted exactly the same columns in every
term.

Take independent copies of the augmented presentations in a direct
sum. Every original column contributes its original norm at most
once. Apply the constraint sampler there, breaking comparisons
between different pieces publicly. The algorithm can use any
dummy order first within each piece. The support proof does not
require the original order of the contracted elements. This proves
the bound, including when a block has live labels in several pieces.

## Only live labels need recursive calls

For a single pilot followed by repair, sampling whole augmented
blocks at rate p gives a stronger accounting detail. Contract the
sampled dummies before the recursive solve. Their own greedy bits
in the sampled model are computable by public order and ranks.
The returned live solution plus these bits is exactly the child
answer needed by the forced-block queries. Each forced block adds
its own dummies as well, using the bounded-block spanning queries
from [block sampling](BLOCK_PILOT.md#3-exact-comparison-budget).
Keep just the live predictions. Thus the expected recursive pilot
volume is p m, **without** a factor b, and the expected Hamming
error is at most k + √((1−p)/p) W. The estimate is conditional
on the chosen slices, with fresh pilot coins. A further repair
square at rate q on the true live direct sum gives total expected
recursive volume at most

    (p + 2q)m + (2/q)(k + √((1−p)/p) W).

This is useful when a preliminary comparison algorithm already
separates the remaining work into disjoint rank intervals. It does
not explain how to find good surrogates for arbitrary matroids.

[Lean](../../LinearMatroid/AtomSlices.lean) checks the dummy support
inequality and restriction and partition of the price sums. The
construction, balance argument and sampling analysis are written
proofs. [Tests](../../scripts/check_atom_slices.py) check all intervals, live
subsets, local dummy subsets and free hidden states on small
instances with private quotas and shared resources.
