# Finding a loser by one maximum

Let P be any comparisons already learned, closed under transitivity.
The vertices of the [possible-exchange graph](SWAP_COMPONENTS.md) are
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
[component decomposition](SWAP_COMPONENTS.md), or keep using the rule
while some cheap minimal ideal exists. For the component variant a local
swap in the induced order lifts to a global swap by taking all forced
predecessors before the adjacent pair and extending the rest. The
component answer depends only on its internal order.

[Lean](LinearMatroid/CliquePeel.lean) proves the single and double
removal claims and the rejection from minimal-ideal count hypotheses.
Existence, iteration and the comparison bound are written proofs.
[The checker](check_clique_peel.py) enumerates all ideals on small
instances and checks each clique, each removal and the total charge.
