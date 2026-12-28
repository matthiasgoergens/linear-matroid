# Projections can miss a graph of pairs

Let Π be any prior on strict orders of n labels. Fix a known graph G.
For an integer h ≥ 1 suppose a hidden subset S, possibly drawn after
seeing Π, satisfies conditionally on every supported order

* each label belongs to S with probability at least 1/h,
* both endpoints of each **nonedge** belong to S with probability
  at least 1/h.

For each S choose an order law Q_S induced by independent atomless
real keys. Put

    D = E_S KL(law(Π restricted to S | S) || Q_S),
    L = Σ_i log₂(2 + degree_G(i)).

**Theorem (written proof).** For every matroid there is a deterministic
comparison tree correct on all orders of expected cost O_h(L + D).
Its construction may use the prior. All structural computation is free.

In particular any O(n) missing pairs are allowed, by Jensen. There
is no degree bound. Even a clique on n/log n labels costs only O(n).
For the [two identical permutations](PROJECTED_PRIORS.md#why-pair-coverage-alone-cannot-finish-the-problem)
take the matching of copies and independently sample one per pair.
Use independent uniforms shifted by list index. Then D = 0.
The same works if the shared permutation is replaced by one whose
full deficit is large but whose random quarter has O(n) deficit.
In that case first sample a uniform quarter of the names and only
then choose copies. The reference still orders the two lists in
sequence. Data processing from the permutation on the quarter gives
the bound on D.

The two ingredients are a way to compress many related greedy scans
and a way to handle popular sources of interval endpoints.

## 1. Compress the changes to a basis

Fix a strict order on s active labels and let B be its greedy basis.
For each row i specify a set C_i and contract any P_i ⊆ C_i, deleting
the rest of C_i. Let B_i be the greedy answer on the outside labels
in their induced order. Assume all sets defining the rows are given
to the decoder. The order itself is hidden.

**Lemma.** Given B, the two vectors of total additions and removals

    a_y = #{i : y ∈ B_i ∖ B},    d_y = #{i : y ∈ B ∖ B_i}

determine every B_i. Their combined sum is at most 2 Σ_i |C_i|.

Indeed use positions in the common order as weights. Each B_i is
the unique minimum among bases of its specified minor. Any other
feasible table with the same totals has exactly the same sum of
weights over all rows, since we start every row with B. Thus every
row agrees. The decoder can enumerate feasible tables. For the size
bound, changes inside C_i cost at most |C_i| and changes outside lie
in the [interface](BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels)
of size at most |C_i|. [Lean](../../LinearMatroid/ScanTotals.lean) checks
the uniqueness argument given strict row optimality.

For example, with at most s rows and |C_i| ≤ b we can send both
vectors in O(s log(2+b)) bits by prefix coding each count in
O(1+log(1+count)) bits and using concavity. The row definitions
still have to be paid for.

## 2. Use the graph only where it is affordable

Learn all directions of G up front. An acyclic orientation is
determined by its indegrees, since a nonempty set of reversed
edges preserving indegrees would contain a directed cycle. The
[orientation algorithm](STAR_ENTROPY.md) thus costs O(L) expected
comparisons. For O(n) edges just compare them directly. Keep only
the orientations in the public history, at O(L) bits once.

Use [projected pilots](PROJECTED_PRIORS.md#arbitrary-product-references)
with exactly the same lift and forgetting rule. Take K = 2²⁴h,
γ = 1/K, scale ratio 1024 and sufficiently large initial m₁
depending only on h. Let a be a large integer depending only on K.
At scale m call a label high if

    log₂(2 + degree_G(i)) > m/a.

Use original degrees throughout. If H_m counts active high labels,
then on every path

    Σ_m m H_m ≤ 2a L

by geometric growth, including when labels remain active many times.
In this stage ignore all edges incident to high vertices. The graph
on active vertices that remains, including isolated high vertices,
has closed neighbourhoods N_i of size at most b = 2^(m/a).

Use [the propagated L and R completions](GRAPH_ANCHORS.md#2-two-completions-from-the-oriented-graph)
on this graph. In L take the largest raw left slot among ancestors
including self. Record one incoming pointer or self to recover its
source. Group labels inheriting the same slot. Sort groups of size
at most K by comparisons, using topological order in larger groups.
Reverse for R. Points stay fixed. A propagated position lies inside
its raw bracket for a nonpoint. Use infinitesimal refinements that
keep all descendants at a point source immediately next to that
point, closer than any distinct raw slot.

Here is the change to the local tests. In each orientation separately
use

    C_i = N_i ∪ {y : source(y) ∈ N_i and its group has size ≤ K}.

This has size at most (K+1)b. There is **no fallback** for neighbours
of large groups. Direct neighbours are correctly ordered even in
a large group, by topological order. For any extra y in C_i earlier
than i in reality, its L source is also earlier and is a neighbour
of i. Its raw slot propagates to i. Either i inherits a strictly
later slot, or they share a small group sorted by comparisons.
Thus y precedes i in L. The reversed claim holds in R.

Consequently the [local tests and rank cancellation](GRAPH_ANCHORS.md#3-the-local-test-needs-only-a-one-sided-guarantee)
apply. In L freeze the predecessors P_i of i inside C_i and vary
the outside cutoff from i's L to its R slot. This gives the L greedy
bit and a lower bound on true membership. In R the corresponding
test gives an upper bound and the R greedy bit. Total charges equal
the number left undecided, and points pay zero. All tests are valid
even on null histories. Sorting small groups costs O(s log(2K))
comparisons per stage of s labels.

## 3. Recover the right endpoint to test against

For each orientation send the pointers, small group permutations
and completion basis. The decoder now knows all C_i. Send all P_i
by encoding the acyclic orientation in that completion of the graph
of requests {i,y} with y ∈ C_i minus i. The graph has at most
s(K+1)b edges, so the indegree bound and Jensen cost
O(s log(2+Kb)) bits. This is just coding, with no new comparisons.

Apply section 1 twice to this completion, first contracting P_i
and then P_i plus i in each row, deleting the rest of C_i. The
same O(s log(2+Kb)) bits suffice. For a charged i the two rows
differ by exactly one outside label y, its [threshold](BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels).
Write j for the source of y in this completion. Its raw position
determines where y lies relative to the anchor chain. We need only
this location, including the side and tie at a boundary, to decide
which raw search bracket of i can contain the threshold.

* For each group of size above K send the source's frozen report.
  Do this in both orientations. Also send each high label's report.
  Point flags are included separately. A promoted point's elementary
  gap suffices, and an anchor is already known. The cost is at most
  4ms/K + 2m H_m bits, since a report uses at most m+3 bits.
* Otherwise, for a low i and an unsent source j we have j outside
  N_i, since y is outside C_i. Both are low. Hence i and j are
  distinct and form a **nonedge of the original G**. The projection
  sees both with probability at least 1/h.

In the first case we need only i in S. There is no independence
assumption on the source whose report was sent. An isolated high
vertex has itself as source. A threshold in a group at an anchor
can be located using the pointer and tie conventions. In particular
the decoder never needs the order of promoted points inside an
elementary gap to test membership in a raw bracket with anchor
boundaries.

## 4. Accounting

Use A = Σ ms and C for total charge weight as in PROJECTED_PRIORS.
Select the last charge per label before checking S. Drop high targets
at cost O(aL). Require the indicated coverage from section 3. For
unsent sources require also that the target be red and the source
blue under independent fair colours. For sent sources just require
a red target. Every candidate survives with probability at least
1/(4h) given the order and pilot coins, because the algorithm sees
neither S nor the colours. Drop crowded and excessive hits, whose
expected weight is O(hn) by the same pilot estimates. The initial
orientations and retained fates do not increase the total information
pilots can spend about S beyond H(S). For remaining weight V,

    E C ≤ 3(4h E V + O_h(L)),      A ≤ m₁ n + 1024 C.

Use the [projection message](PROJECTED_PRIORS.md#a-message-that-never-reads-keys-outside-the-projection)
with the fields above replacing ordinary threshold vectors. No
previous frozen reports are needed to compute later posteriors.
For a fixed message read the nonselected S keys. The anchor rank
list places every unsent required source j because it is blue.
Its frozen report follows from the pilot prefix. Sent reports can
be used directly. Thus each selected target is constrained to one
rounded interval of mass at most 2^(−m/2). These tests still multiply
under the product reference for a fixed message. As before,

    E V / 2 ≤ D + E length.

The pointers, permutations, flags, predecessor sets and row codes
together cost at most c s (1 + log₂ K + m/a) per stage for an
absolute c. Choose a then m₁ sufficiently large that this is at
most ms/K. High reports cost O_h(L) overall. Large sources use
at most 4ms/K. Pilots and the two sorted anchor lists use at most
2 E A/K + O(n) expected bits. Thus

    E length ≤ O_h(L) + 7 E A/K.

Substitution gives coefficient 1024 · 24h · 7/K below 1/2, proving
the claim including the terminal sort. Fix the random tape by
averaging. [Lean](../../LinearMatroid/ScanTotals.lean) checks absorption.
The probabilistic and algorithmic arguments remain written proofs.

The remaining requirement is substantial. For a uniformly shuffled
list repeated in many copies, pairs of copies of a name can all be
strongly correlated. Paying for their cliques can cost L of order
n log n. This criterion alone does not give the worst-order result.

## Computing and checking many nearby minors

Suppose the optimal basis B for the common order is available. For
each of s requested minors of this s-element matroid, perform its
at most b deletions and contractions in a fixed public sequence.
The restrictions are known before the computation. Take b ≥ 1.

* Deleting an outsider or contracting a winner leaves the surviving
  basis unchanged. Deleting a winning coloop just removes it, and
  contracting a loop just deletes it.
* When deleting any other winner, replace it by the earliest
  exchangeable outsider. When contracting any other outsider, remove
  the latest exchangeable winner from its fundamental circuit.

For deletion, greedy on the restriction retains every surviving
winner by predecessor inclusion, so only one position must be filled,
and optimality gives the claimed choice. Contraction follows by
reversing the order and dualising. Thus each row needs at most one
extremum per edit. At each depth batch all outstanding requests
of each kind using [set maxima](../../THEORY.md#verification-and-sampling).
This computes the full table in expected O(sb) comparisons on each
fixed order. In particular a bounded number of edits per row costs
linear comparisons overall once B is known.

There is a smaller bound for **checking a proposed history**.
Given B and all the intermediate answers, first check the structural
conditions. All requested exchange sets are now known simultaneously.
Compute both types of extrema on at most sb requests in expected
O(s log(2+b)) comparisons, checking each proposed update against
its exact answer. Verify B separately in expected O(s) comparisons
if needed. Acceptance implies correctness by induction, including
when some submitted intermediate bases were initially untrusted.

Even the entire correct history has an O(s log(2+b))-bit description
given the matroid and edit instructions. Send B and use section 1
on **all intermediate rows together**. Their total change count
is at most 2sb². There are still only two count vectors of length s.
This claim uses the same underlying order for all the scans. General
adaptive set requests need not satisfy it.

**Update.** [Batch bases](../batches/BATCH_BASES.md#minor-histories) now computes
these histories for the cost of verifying them and gives a matching
worst-case lower bound.

For a uniform matroid, successive deletions of winners can reveal an
ordered list of replacements. Thus the intermediate answers can
genuinely contain more information than just a final set. The
compressed history bound leaves room for a logarithmic dependence
on b even when those replacements must all be reported.
