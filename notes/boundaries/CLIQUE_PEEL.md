# Finding a loser by one maximum

**Update.** [Run advice](RUN_ADVICE.md#application-to-arbitrary-matroids)
gives an entropy bound for exposing blocks of bounded clique number.

Let P be any comparisons already learned, closed under transitivity.
The vertices of the [possible-exchange graph](../exchanges/SWAP_COMPONENTS.md) are
the labels. An edge means that swapping the two when consecutive can
change the minimum basis in some extension of P. Let ω be its clique
number, n the size and r the rank. Break ties by label.

**Theorem.** For nonempty input one can finish deterministically in at
most (ω−1) min(r,n−r) further comparisons. The graph can be dense.
The algorithm does not need to know ω. Unweighted searches are free.

## Peel from the top of an ideal

Maintain K, initially empty, consisting of labels known to lose in
**every** extension of the current order constraints. For every ideal
A we have

    r(A) ≤ |A − K|,

since we can put A first and greedy takes r(A) labels from it. Until
|K| = n−r there is strict inequality at least on the whole set.

Choose any inclusion-minimal ideal A with strict inequality. Let T be
its maximal labels. Find the heaviest x in T with |T|−1 comparisons.
Add the inequalities putting all of T − x before x, take transitive
closure, mark x in K and repeat. Stop and return the unmarked labels
when |K| = n−r. The labels in K stay in the matroid throughout.

**Why this works.** For every y in T, the ideal A − y has equality.
Monotonicity of rank therefore gives

    y ∉ K,    r(A − y) = r(A) = |A − K| − 1.

All of A − x precedes x after the maximum query since every element
of a finite ideal lies below some maximal element. Thus x is spanned
by earlier labels even if some labels outside A interleave. The new
mark is sound.

For distinct y,z in T the ideal A − {y,z} has rank r(A)−1 by the
same equality. Both labels are available there, either raises rank,
and together they raise rank just once. Hence T is a clique. Learning
comparisons can only remove possible exchanges, so all queries cost
at most ω−1. This proves the bound with n−r. In the reversed dual,
the optimal basis is the complement on each extension. Reversal
therefore preserves the possible-exchange graph and gives the bound
with r. Empty input needs no comparisons.

## Scope

For example take the uniform matroid of rank 3m on three known sorted
chains of length 2m each. Every clique has size at most three because
each edge is an incomparable pair. But for any two chains, positions
i,j between m and floor(3m/2) can exchange by first taking i−1 and
j−1 labels and 3m+1−i−j labels of the third chain. This gives quadratic
edge count for m ≥ 2. Merging also works on this example. The theorem
requires no chain cover of the ground set.

In the opposite direction the maximum rule alone can waste quadratic
work on a balanced uniform matroid. Choose an arbitrary r+1 labels,
remove their maximum, replenish with a fresh label, and repeat. The
remaining r need not have any learned comparisons between them if
only the consequences that each beaten label precedes the maximum are
retained. [Selection on a component](FRONTIER.md) handles such cases.

**Preparation target.** It suffices to spend expected O(n) comparisons
bringing the expected clique number down to a constant. More locally
one can solve just the components of bounded clique number by the
[component decomposition](../exchanges/SWAP_COMPONENTS.md), or keep using the rule
while some cheap minimal ideal exists. For the component variant a local
swap in the induced order lifts to a global swap by taking all forced
predecessors before the adjacent pair and extending the rest. The
component answer depends only on its internal order.

[Lean](../../LinearMatroid/CliquePeel.lean) proves the single and double
removal claims and the rejection from minimal-ideal count hypotheses.
Existence, iteration and the comparison bound are written proofs.
[The checker](../../scripts/check_clique_peel.py) enumerates all ideals on small
instances and checks each clique, each removal and the total charge.

## Charging a single simultaneous circuit

There is a sharper bound that can exploit a comparison transcript
even when the graph has very large cliques. For every ideal I let

    N_I = (M/I) restricted to the labels available immediately after I.

Define c(x) as the largest size of a circuit through x in any N_I,
or 1 if there is none. These are unweighted quantities. With G the
true minimum basis, the above algorithm costs at most

    ∑_{x outside G} (c(x) − 1).

A bound known before seeing G follows by maximising the sum over
cobases. One can also use the analogous bound for the dual in the
reversed transcript, choosing the direction with the better guarantee.
In particular a bounded **average** c suffices for linear comparisons.

**Proof.** At a peel let A be the first deficient ideal and T all
its maxima. Removing any nonempty U ⊆ T gives a proper ideal, and
none of the removed labels are marked. Thus

    r(A − U) = r(A) + 1 − |U|.

Put I = A − T. Every member of T is available after I. The formula
says that T has rank |T|−1 in N_I and every proper subset is
independent. Hence T itself is a circuit, including the possible
singleton case. This is stronger than the pairwise clique test.
Adding comparisons can only remove ideals and shrink their available
sets. Every new circuit under consideration was already present
at the same ideal in the original transcript. Charge the |T|−1
comparisons to the newly marked loser. Each loser is charged once.

Every circuit here induces a clique, by taking the remaining circuit
members first to witness each edge. The converse size bound can fail
arbitrarily badly. For example take the cycle matroid of the complete
bipartite graph K_(2,m) with no comparisons, m ≥ 2. Every pair of
edges lies on a four-cycle, so the clique number is 2m. Every circuit
in every minor has size at most four, since a circuit of a contraction
lifts to a circuit by adding contracted elements. Thus even the
primal rule costs at most 3(m−1) comparisons. More generally this
extends the bounded-circuit argument to conditional circuits at the
frontiers of a partial order.

**A preparation test.** For each circuit of size greater than b in
any N_I, require that at least two of its labels become comparable.
It suffices to choose a graph of queries containing a pair inside
each such circuit. Another option is to sort overlapping subsets
with total sorting cost O(n), requiring that some subset meet each
large circuit at least twice. The property survives arbitrary query
outcomes. Then peeling costs at most (b−1)(n−r). For example one
may sort all labels with c(x) > b when there are O(n/log n) of them.
The test alone cannot handle all matroids. With no comparisons in
U(r,n), b < r+1, every r+1 labels form a circuit. A graph of direct
queries meeting them all must have independence number at most r.

[Lean](../../LinearMatroid/CliquePeel.lean) proves the simultaneous
availability and rank identities in `frontier` and `circuit`.
[The checker](../../scripts/check_clique_peel.py) enumerates the initial conditional
circuits and checks the charge and rank identities through every peel.

[Mixing directions separately for each label](MIXED_PEEL.md) gives
a sharper deterministic bound in terms of one-sided certificates.
