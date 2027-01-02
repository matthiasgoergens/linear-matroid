# The useful rows need no description

The [sparse posterior theorem](POSTERIOR_ROWS.md) used a short record
to name both the rows and their thresholds. Now it only has to name
the thresholds. **The record can make an offer on every row.**
Which offers matter may depend arbitrarily on the whole input.
We can even drop the direction from each offer.

## A sufficient condition for linear comparisons

Minimise in strict order. Write D(p,q) = |G(p) − G(q)|. Use any
finite public menu of rows. Each row tests a target against a known
sorted chain. Give each order q a record of h bits specifying one
position jᵢ(q) per row. Give it arbitrary private weights

    0 ≤ uᵢ(q) ≤ 1,       Σ uᵢ(q) ≤ m.

For every p choose nonnegative d(p) and vᵢ(p) such that for every q

    D(p,q) ≤ d(p) + Σᵢ vᵢ(p) uᵢ(q) [p,q differ on row i at jᵢ(q)].

The tests can differ depending on q even at fixed p. Neither vector
needs a short description. A blank offer can use zero weight.

For positive integers k,b, there is a randomised comparison tree
of depth at most

    2bk(h+m) ⌈log₂(120k)⌉

rounded up to whole visits, returning a basis with expected misses
on each input p at most

    d(p) + Σᵢ vᵢ(p)/k + n/b.

Thus on every minor it suffices to prepare rows in expected linear
comparisons with h,m and total v all O(n) and d uniformly below
5n/64 by a linear margin. Choose k,b sufficiently large constants
and use [thinned repair](../repair/THINNED_SQUARE.md). This condition
is open. For instance a basis mask can specify the last chain
member forced before each target by optimality and the public
comparisons. We could now pay only for a private selection of these
tests, if the displayed distance inequality holds. For one test per
row the earlier [product rule](POSTERIOR_ROWS.md#two-applications)
already works and permits unbounded u. With short descriptions of
the active rows and true signs the [deterministic method](../prices/FIXED_PROBE.md)
has a better dependence on k.

## Proof

Fix a prior. Keep two separate accounts. The posterior on orders
selects a row. A population of the 2^h records, initially one copy
each, selects the comparisons within it. A request is live for q
if its position still has unknown comparison outcome.

While some row has posterior mean of uᵢ(q) times its live indicator
above 1/k, visit it. Use ⌈log₂(120k)⌉ weighted median probes of
live record positions. A probe resolves everything on one side
including its pivot, so the surviving mass is at most 1/(120k)
of total mass. Multiply the weights of these survivors by 16.
The same row may return. The tree is finite since every visit
resolves at least one new comparison.

Let V count visits. For any record still unresolved at the end of
U of these visits, its final weight is at least 16^U. Total weight
is at most 2^h (1+15/(120k))^V. The
[integer bound](../../LinearMatroid/DirectedProbe.lean) gives

    16 k U ≤ 4 k h + V.

Charge the actual q its live weight at entry to each visited row.
If the visit settles its position this weight never returns on that
row. Otherwise charge at most one to an unresolved visit of its
record. Thus total charge is at most m+U pathwise, while in
expectation it is at least E V/k by the choice of rows. Consequently

    15 E V ≤ 16 k m + 4 k h.

At a completed leaf draw p independently from the same posterior
as q and predict G(p). Hold p fixed. A differing test in the
inequality must still be live for q. The stopping condition gives
mean cost at most d(p)+Σ vᵢ(p)/k. The independent draw has the
same marginal law as the true input, so this bounds prior expected
loss minus the actual input's bill by zero. Stop after ⌈2bk(h+m)⌉
visits and output any basis on overflow. Markov costs at most n/b,
with zero charge handled directly. Finite minimax applied to loss
minus the input's bill gives the claimed single mixture for all
orders.

The proof also allows an h-bit tape per order and a causal decoder.
At each history, before selecting a row, every tape supplies a
position on every row. Use its current position and the private
weight for that history in the selection test. Require the distance
inequality with these offers at every possible stopping history,
for orders extending it, with the same upper bounds on d and
total v per input. On a run of the actual input, the sum of weights
at visits that settle a previously live request must be at most m.
For instance, bound the sum over distinct (row, position) pairs
of the maximum weight assigned to that pair along the path.
A changed position then has a separate fee, and a settled position
can never be charged again. Each visit resolves at least one new
comparison, so there is no need for a time limit on the decoder
beyond termination at each step.

A simpler static alternative lets a private mask pick among
several positions per row by making a public copy for each option,
with one shared price budget over those copies.

## Checks

[Lean](../../LinearMatroid/MaskedRows.lean) proves the unresolved,
pathwise charge and aggregate visit bounds using
[median search](../../LinearMatroid/ChainProbe.lean) and the existing
mass calculation. The posterior algorithm, output averaging and
minimax step are written proofs. [The checker](../../scripts/check_fixed_probe.py)
enumerates reached posterior branches on eight random finite laws
of 70 worlds each with 1,024 records and private active subsets.
