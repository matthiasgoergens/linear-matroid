# A tree of large local matroids with small interfaces

[Greedy error under submodular minimisation](../adaptive-tests/PROJECTED_VARIATION.md)
never increases when replacing a local table. This gives several
bits per cut with unrelated groupings on different edges, and an
exact comparison bound for unions of overlapping matroids.

[One bit across each cut](SPLIT_WIDTH.md) charges the smaller of
the connectivity before and after a prefix, maximised over prefixes.
The charges add on a tree and give expected linear comparisons for
bounded width even when ordinary connectivity is unbounded.

[Arbitrary branching](PORT_BRANCH.md) costs O(n (A + log₂(k+2)))
comparisons for slot substitution trees with local minor solver
rate A and slot-group connectivity at most k in each endpoint.
Binary endpoints always give k = 1.

[Selective meld](../heaps/SELECTIVE_MELD.md) lets the winners on one
side compete with the losers on the other. This handles arbitrary
trees of direct sums and free products at linear comparison cost
above uniformly linear leaf solvers.

**Theorem (written proof).** Put disjoint sets of private labels at
the nodes of a tree. Allow arbitrary integer submodular costs

    C_v(s,X)

on the incident Boolean interface bits s and the subset X of local
labels. Require every label increment to be zero or one. Each bit
is shared by the two ends of one edge. Write d ≥ 1 for a bound on
the number of incident bits at a node. The global rank of a subset
is the minimum total cost over shared bits, normalised at the empty
set. This is a matroid rank by partial minimisation and unit increments.

For fixed s, normalise C_v(s,·) at the empty set to get a local
matroid. Suppose its minors admit exact optimisation at cost A per
remaining label, uniformly over v and s. Then the whole tree takes

    O(n (A + log₂(d+2)))

comparisons. Deterministic local solvers give a deterministic bound.
Las Vegas bounds on every order work too. We count only comparisons
and allow exhaustive unweighted computation. There is **no size bound
on the local matroids**, height bound, or charge for the total number
of times a label is passed up the tree.

In particular this resolves the [long chain of slot substitutions](PORTS.md#mixing-algorithms)
when every node has a bounded number of children, even if a slot
group takes almost the entire preceding subtree. The local solvers
need only handle the two endpoint matroids and their minors. See
Section 4 for the precise translation.

## 1. Delay each chunk to its last key

Use increasing strict weights with public tie breaks. Orient the rank
r to be at least n/2, dualising and reversing the order if necessary.
For duality use the table |X| + C_v(complement s, complement X),
then normalise globally. Contracted labels are permanently present
and deleted ones permanently absent in their local table. These
operations preserve the hypotheses since dual local solves reduce
to primal ones by reversal and complementation.

For a vertex with m ≤ 1024d² labels, leave its labels at their
actual keys. We explain below how to encode such a vertex exactly.
At each larger vertex, use selection to partition its labels into
consecutive chunks of size

    t = ⌊m/(16d)⌋

except possibly the last, identifying the maximum of each. There
are at most 32d chunks. Split recursively at chunk boundaries by
median selection to spend O(m log₂(d+2)) comparisons. There is no
need to sort the interiors.

Build one auxiliary instance whose labels are as follows.

* At a small vertex use the original labels unchanged.
* At a large vertex, for each chunk I put one probe for each incident
  bit j at the last key of I, then |I| copies at the same key. Use
  this public order within the batch. Probe j contributes 1−s_j
  when present. Add a fixed bias −t|s| at this vertex.

For fixed s, a completed batch of copies means to add **the whole
chunk** to the local argument of C_v. No separate private solver
is run in building the instance. At empty and full prefixes the
original arguments are unchanged.

### Realising this with ordinary unit labels

Use one extra bit z_I per chunk, including singleton chunks for
small vertices. The central cost is

    C_v(s, union of I with z_I = 1)

plus the bias if applicable. This is submodular since taking
unions of disjoint chunks preserves meets and joins. Each copy in
I contributes 1−z_I when present. Singleton labels at small vertices
use the same rule. Minimise over the extra bits. When all batches
are complete or absent, the result apart from bias and probes is
exactly C_v evaluated on the completed chunks. Indeed absent chunks
may be dropped by monotonicity, and including a completed chunk
increases C_v by at most the cost |I| of omitting it. Intermediate
copy counts just use this same minimum.

These are [ordinary submodular tables](TABLE_RANK.md) with singleton
input labels. Route the O(d²) bits at each vertex through a binary
tree of copies, enforcing equality on repeated bits. Attach the
original neighbouring interfaces and the single-label terms at
ports of this tree. Equality uses two directed implication penalties,
each submodular, with penalty greater than the total range of the
other terms. Internal states then have consistent copies at every
minimum. The expanded network is a tree with O(d²) bits per edge.
The [interface probe algorithm](TABLE_PROBES.md) solves it exactly
in O(n log₂(d+2)) comparisons, since the number P of added probes
is at most n/32. Comparisons of synthetic keys use at most one
original comparison.

## 2. Recover many certified winners

Use greatest minimisers in the original interface bits, eliminating
all auxiliary bits. Recall [the two minimiser facts](TABLE_PROBES.md#preliminaries).
They grow by inclusion as the scan proceeds. A label wins precisely
when its increment at the preceding greatest minimiser is one.
In particular a losing probe reads a one. For a chunk I put these
answers together as a vector z on the original incident bits.
It may mix readings taken at different instants.

Just before any probe, compare the auxiliary objective with the
original one just before the batch key. Do the same immediately
before any unchanged small-vertex label. At each large vertex the
delayed local argument omits at most t original labels. Hence the
difference of local costs before bias and probe terms is in [−t,0]
at **every** bit setting. The bias decreases by at least t at any
strict inclusion on these bits and probe contributions are decreasing.
Therefore the total difference is nonincreasing. By the minimiser
comparison lemma the original greatest minimiser is contained in
the auxiliary one. The claim uses no bound on the number of active
batches elsewhere in the tree.

Mark every winning small-vertex label in the auxiliary answer. Each
is a true winner by this containment and diminishing returns.
For each large-vertex chunk I let J consist of the earlier chunks
there. On I solve the local matroid at setting z with J contracted
and all later chunks deleted. Mark its winners. Each is a true
winner too. The original state before that label is contained
coordinatewise in z by growth up to the last key and containment
at each probe. The local predecessor set is exactly the one used
in the local solve. **Only one setting per chunk is needed.**
Consequently the total charge for local solves is at most An.

## 3. Count the marks

Freeze a greatest auxiliary minimiser just after the probes of I.
Its incident bits s contain z. The increase of the global minimum
over all copies in the batch is at most the increase with these
original interface bits frozen and the extra bits reoptimised.
That increase is

    C_v(s,J ∪ I) − C_v(s,J) ≤ C_v(z,J ∪ I) − C_v(z,J),

the number of marks from this chunk. This is a count comparison.
No individual synthetic copy needs to stand for a particular winner.

Write b for the auxiliary rank. At the full prefix the loss from
the bias is at most ∑ td ≤ n/16 and probe contributions are
nonnegative. At the empty prefix the bias only lowers the minimum.
Thus b ≥ r−n/16. The number of marks is at least

    b−P ≥ r−n/16−n/32 ≥ 13n/32.

Contract the marks in the original oriented problem and solve the
remaining minor recursively. All marks belong to its parent's true
basis. The geometric decrease proves the theorem. In particular large
local nodes need not be forwarded through an unbounded chain of
local solvers.

## 4. One bit for an entire group of interchangeable slots

Use [quotient-pair substitution](PORTS.md). A child has lower and
upper ranks q,l with difference g on its full ground. Its parent
has g interchangeable slots. For fixed other arguments let p(i)
be parent rank at i slots. Its increments up to g are nonincreasing
zero-one bits by symmetry and diminishing returns. Hence

    p(i) = min(p(0)+i, p(g)),
    q(X) + p(l(X)−q(X)) = min(l(X)+p(0), q(X)+p(g)).

Use one bit per edge. Zero selects the child's upper rank and
leaves that slot group empty at the parent. One selects the lower
rank and fills the group. These minima can be taken successively
for all groups, giving exactly the expanded rank. Locally the
chosen endpoint is evaluated on private labels plus all slots
in groups with bit one. At a fixed endpoint this is submodular
by disjointness. Switching upper to lower has nonincreasing
increment q−l by the quotient condition, also as whole groups
are added. This gives joint submodularity. At fixed bits the
local matroid is an endpoint minor, with full groups contracted
and empty groups deleted. The root can use either fixed endpoint.

Thus bounded branching suffices for linear comparisons whenever
endpoint minors are uniformly linear. Arbitrary forwarding volume
is allowed. With unbounded branching the logarithmic degree charge
can matter. A single arbitrary matroid at a vertex still requires
its own local solver.

## Checks and formal scope

[PortTree.lean](../../LinearMatroid/PortTree.lean) proves the slot identity
from the scalar slot axioms, the local bias inequality, the charge
for a whole chunk and the number of marks given the rank bounds.
[TableProbes.lean](../../LinearMatroid/TableProbes.lean) covers the
minimiser and coordinate arguments. The auxiliary table construction,
comparison algorithm and recursion remain written proofs.

[The checker](../../scripts/check_port_tree.py) generates 2,000 trees with local
binary ranks and modular costs on bits. Direct enumeration of
minimisers and local prefix scans stand in for the comparison
algorithms. It deliberately uses small chunks even at vertices below
the cutoff, so it tests safety and charging without assuming the
asymptotic size budget. All 28,366 marks were correct. In 226 chunks
the vector assembled from individual probes differed from the final
state immediately after those probes.
