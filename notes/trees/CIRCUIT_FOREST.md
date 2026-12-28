# Which circuits can one laminar relaxation preserve?

[Simultaneous packs](SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

The full-family characterisation of laminar matroids by
[Fife and Oxley](https://www.math.lsu.edu/~oxley/LaminarMatroids_revised.pdf)
uses comparable closures for intersecting circuits. Here we want
to keep only a specified list of circuits of an arbitrary matroid M.
The other circuits are allowed to become independent. For a partial
list it is essential to test paths of intersections.

## The component test

Connect two labels if some listed circuit of rank at most k contains
both. For each listed C let B(C) be the component containing C at
threshold k=r(C). A singleton loop uses its own component.

**Theorem.** There is a laminar matroid relaxation preserving all the
listed circuits if and only if

    r(B(C)) = r(C)    for every listed C.

Process the circuits by increasing rank, merging all blocks a circuit
touches. Check the rank of the union against that of the new circuit.
Ties may be processed one at a time. This is entirely unweighted.

**Sufficiency.** The components at increasing thresholds are nested
or disjoint. Give each B(C) its true rank as quota and include E
with quota r(E). Every M-independent set survives. C violates the
quota on its component, and every proper subset is still independent.
Sequential processing of ties also gives a laminar family and the
same proof applies if its checks pass.

**Necessity.** Some quota A(C) of the relaxation must exclude C.
Since every proper subset of C is independent and M-independent
sets survive, A(C) must contain C and have M-rank r(C). Follow a
path from C through circuits of no higher rank. Maintain one quota
enclosing C and the current endpoint. The next circuit's quota
intersects it, so the larger of the two contains C and the next
endpoint. Its rank is at most r(C). Thus every reached label lies
in the M-closure of C. This proves the test, including when all
equal ranks are merged at once.

## Minimal obstructions occur on paths

A failure gives a sequence of successively intersecting circuits
C,…,D with no rank above r(C) and D outside the closure of C
in the sense that some member is outside. Choose a shortest such
sequence, over all starts. The endpoint closures are incomparable,
since r(D) ≤ r(C) and containment in the reverse direction would
force equality. All interior ranks are strictly below both endpoint
ranks. Indeed if a largest internal rank at X were at least r(D),
minimality first forces X into the closure of C and then D into
the closure of X. Also there are no shortcuts by nonconsecutive
intersections. Conversely every such path obstructs preservation.

**A rank-three binary example.** Take a chain of distinct parallel
copies x₀,…,xₘ of e₁, with m ≥ 1. Add e₂, e₁+e₂, e₃, e₁+e₃.
List only the circuits

* {x₀,e₂,e₁+e₂} and {xₘ,e₃,e₁+e₃},
* {xᵢ₋₁,xᵢ} for i from 1 to m.

The two triangles are disjoint. Every intersecting pair has
comparable closures. Yet merging all those pairs of parallel
copies links the triangles, so their rank-two test sees rank three.
Removing any one listed circuit makes the rest compatible. Even
bounded rank therefore gives no fixed bound on the size of a
minimal obstruction to preserving a **partial** list.

## A common reference basis eliminates long obstructions

Fix a basis A and take any subset of its fundamental circuits.
Write Cₓ = {x} ∪ Sₓ, where Sₓ is the set of exchangeable rows of A.
Then the list can be preserved exactly when the Sₓ are laminar.
Necessity follows by considering intersecting circuits since
cl(Cₓ) ∩ A = Sₓ and cl(Cₓ) = cl(Sₓ). For sufficiency use the quota
on each distinct nonempty S, enlarged to

    S ∪ {x on the list with nonempty Sₓ contained in S}.

These sets are laminar and the enlargement adds no rank. Use
singleton loop quotas for empty neighbourhoods. This proof also
handles repeated neighbourhoods.

In particular if the actual optimum is known to be A, the minimum
number of its fundamental circuits that must be sacrificed is a
minimum vertex cover in the crossing graph of the Sₓ. This is a
structural statement. The optimiser does not get A for free.

## Application to predicting a basis

On a prior over orders, for each true loser x choose any circuit
containing it with every other member cheaper. The choice can depend
on the whole order. Give a circuit weight equal to the expected
number of times it is chosen. All these computations use the prior,
without seeing the actual order. They can be repeated on a posterior.

Delete circuits of minimum total weight to pass the component test.
Equivalently hit every obstructing path. Let the cost be D. A single
[laminar solve](../heaps/DIRECT.md) misses at most D true winners in expectation.
Indeed each retained circuit forces rejection of its last label.
So each false positive charges a deleted witness. The bases have
equal size. This also proves the same bound with the best joint
choice of witnesses and retained family.

Every circuit has rank gap zero or one in a relaxation. Hence D
is also exactly the best total weighted rank gap on these rows in
the [forest scheduling theorem](../heaps/QUOTA_FOREST.md). Larger prefix
rows in that theorem can give a better prediction guarantee, since
a relaxation may reject x without keeping a particular circuit.
On [low learning rate priors](../prediction/RECORD_RATE.md) the same posterior
argument as for [delayed jobs](../heaps/QUOTA_SCHEDULE.md) forces expected
D at least half the sum of the smaller membership probabilities
up to o(n), even with a linear comparison preparation. A positive
route is to use comparisons that remove many conflicting paths by
showing their endpoint witnesses cannot both be needed across the
remaining possibilities.

## Checks

[Lean](../../LinearMatroid/CircuitForest.lean) proves the component
construction is laminar, covers each circuit, and passes the rank
test whenever enclosing laminar sets of the requisite ranks exist.
The quota interpretation, path simplification and predictor are
written arguments. Run `python3 -B scripts/check_circuit_forest.py` to
compare with an independent enumeration of binary quota trees on
1,236 small families, and to check eight minimal obstruction paths.
