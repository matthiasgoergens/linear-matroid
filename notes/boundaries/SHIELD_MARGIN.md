# What does extra contraction rank buy?

[Sparse pair requests](REQUEST_SLACK.md) give matching comparison
bounds at every slack, including the transition to zero queries.

The [series pairs and graphic requests](SHIELD_REDUCTION.md) give two
different answers. All comparisons below are on unmarked keys. As in
[adaptive shielding](ADAPTIVE_SHIELD.md), one contraction must suppress
all marks for every interleaving still consistent with the transcript.

## Series pairs give exactly the majority margin

Start with M of rank r, replace each label i by a pair aᵢ < xᵢ and
mark xᵢ. Fix any transitively closed comparison transcript P on the
a-keys. Let d be the minimum rank of a shield on this transcript.
For a set C in M define

    U(C) = {i : C and the known strict predecessors of i do not span i}.

These are exactly the possible winners after contracting C. Put just
the strict predecessors before i to see necessity. Then

    d = min_C (2r_M(C) + |U(C)|)
      = 2r − best contraction majority margin.

Indeed the projected rank is w = r − r_M(C), and the
[majority margin](../certificates/MAJORITY_CORE.md) is 2w − |U(C)|. Thus if the
shield price is r+s, the best margin is r−s. This is an identity
at each transcript, before any expectation or choice of algorithm.

**Decode.** For an arbitrary shield W let C be the labels with both
copies in W and V those with just the marked copy in W. For i outside
C and V, xᵢ is absent. Its available predecessors include aᵢ, so adding
xᵢ completes pair i. The already complete pairs are contained in C
and the strict predecessors of i. Since xᵢ must be spanned, i is
spanned by those original labels. Thus U(C) is contained in V.
The series rank counts all pairs met, plus r_M(C), so is at least
2r_M(C) + |V|.

**Encode.** Replace C by a basis I of C without changing U(C).
Contract both copies of I and just the marked copies of U(C).
This has the indicated rank. For any i outside U(C), its known
predecessors outside U(C) can be removed from the span test. In
topological order each such predecessor is already spanned by I
and its own predecessors in U(C), all of which precede i by
transitivity. Therefore the completed pairs at xᵢ suffice to span
it. Marks in U(C) are already contracted.

[ShieldMargin.lean](../../LinearMatroid/ShieldMargin.lean) proves the
budget equivalence for every k, including dependent contractions,
using the rank construction in [SeriesShield.lean](../../LinearMatroid/SeriesShield.lean).
It assumes a finite enumeration with its counting function and a
well-founded transitive predecessor relation. The list V may include
extra candidates, which can only raise the cost.

**Algorithmic consequence.** Orient to the smaller rank. Finding
shields of expected price at most (2−ε)r for any fixed ε > 0 in
expected linear comparisons on every such series instance suffices
for exact expected linear optimisation on arbitrary matroids.
Use the decoded contraction and list in the majority recursion.
It suffices to cover the density range specified there. Conversely
an exact solver gives price r. The trivial price 2r comes from
doubling any basis and needs no comparisons. The open task is
beating it by a fixed fraction. No individual winner need be known.

## All pair requests give exactly a chain

Take the graphic example with u spokes and a request vertex for
every unordered pair of spokes. There are g = u(u−1)/2 requests.
Each request has two marked edges, each required to follow its
own endpoint's spoke. Let ℓ be the longest chain of the spoke
transcript P (zero on empty input). Then the minimum shield rank is

    d = g + u − ℓ.

**Upper bound.** Contract all spokes outside a longest chain.
For each request incident to such a spoke attach the request vertex
to its contracted endpoint. Otherwise attach it to the earlier chain
endpoint. Each other marked edge is now spanned using its own spoke
and, if needed, a certified earlier chain spoke. These contractions
cost exactly g + u − ℓ.

**Lower bound.** Every request vertex must touch W. Otherwise it
stays isolated even with all spokes added. Thus every component of
W other than the root component contains a spoke endpoint. If there
are k such components, the graphic rank is g + u − k. We show that
the transcript already contains a chain of length k.

Fix any compatible order and list the nonroot components by their
earliest spoke. Take two components A before B in this list. Let i
be the earliest spoke of A and j **any** spoke of B. The request
for i,j attaches to exactly one of the two components. It cannot
attach to B. To suppress its edge to i we would need a spoke of B
among the known predecessors of i, which is impossible. Hence it
attaches to A. Suppressing the edge to j now requires **some** spoke
of A certified earlier than j. Indeed the available extra edges are
only spokes, and the path has to leave the nonroot component A.

Start anywhere in the last component and follow such certified
predecessors back through consecutive components. This gives the
chain. Its labels need not be the actual component minima. The
proof uses an arbitrary compatible order, available by free
structural computation.

Consequently with integer slack 0 ≤ s ≤ u above g, the task is
exactly to learn *any* chain of length k = u−s. Sort k predetermined
keys for the upper bound. Under uniform random spoke order, each
leaf with a certified k-chain has probability at most 1/k!, even
if the chain was chosen adaptively. The binary tree therefore needs
at least log₂(k!) comparisons on average, also after fixing and
averaging the coins of an always-correct algorithm. This gives
Θ(k log₂ k) for k ≥ 2 and zero for k ≤ 1.

The graph has quadratically many marks. This obstruction concerns
cost in the number of unmarked keys. It rules out linear cost in u
even with slack a fixed fraction below u, while allowing linear cost
in the total number of labels.
