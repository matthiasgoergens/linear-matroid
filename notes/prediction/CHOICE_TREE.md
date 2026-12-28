# Choosing among exponentially many candidate bases

See [menu filtering](MENU_FILTER.md) for a complementary result using
affine dimension or functional dependence.

Suppose a family of sets is presented on a binary tree whose leaves
are the n labels, one per leaf. Each node has finitely many states.
A leaf state specifies whether to take the label. Each internal state
lists allowed pairs of child states. For each pair take **all** unions
of one answer from each child state. Allow overlaps between families.
Remove empty states and give the root one accepting state.

No bounds are imposed on the number of allowed pairs. Construction and
set operations are free. We want the lexicographically preferred set,
meaning that at the cheapest label on which two sets differ, we prefer
the one containing that label. Break all weight ties consistently.

**Theorem.** Write s(v) for the number of states and m(v) for the
number of labels below v. The answer takes at most

    ∑ over nonroot v of min(m(v), s(v)−1)

deterministic weight comparisons. In fact replace s(v) by the number
of *distinct best answers* at v for the given input.

In particular a bounded number of states works on trees of arbitrary
depth. A balanced tree with s(v) ≤ C m(v)^α for any fixed α < 1 also
works in linear comparisons, by summing the geometric charges
C m(v)^(α−1) along each leaf's path for a constant-factor size balance.

## A summary shared by all pairs of states

Compute the lexicographically preferred answer for each state. Only
the best answer for a child state need ever be used. Improving the
choice in that child while fixing the sibling improves their union,
since their label sets are disjoint.

For every pair of distinct best answers consider the cheapest label
where they differ. Pass up the sorted list of **distinct** such labels.
At a leaf there is at most one. At an internal node merge the two
child lists. This is the only step that touches weights.

Among proposed unions, their first difference must be the first
difference in one of the two children. Hence just scanning the merged
list suffices to compare any two proposals. Choose each state winner
and pass on the sublist still deciding some pair of winners.

Why is this short? Start with one group containing all the state
answers. Scan the merged list in order, splitting groups by membership
of the current label. Retain precisely the labels that cause at least
one split. Each increases the number of groups, which can never exceed
the number of distinct answers. This proves the theorem, since each
nonroot list pays for just one merge.

## Application to arbitrary matroids with a promise

Suppose the root family consists of bases of a known matroid and
contains the true optimum G. Greedy fills every cheap prefix to its
rank, so G wins lexicographically. No intermediate state needs to
describe a matroid. No other promise is required on the weights.

For a [diffuse prior](POSTERIOR.md) it suffices for this family to
contain G with constant probability and have linear comparison budget.
Run the algorithm and [verify](../../THEORY.md#verification-and-sampling)
its candidate. Each successful verification leaf earns at least
V²/n in squared movement by the [short-list argument](RARE_SCALE.md).
This excludes such covers on hard priors. The construction can depend
on the prior, as it uses only the known law of G.

For instance take any matroid in which choosing one label from each
of b prescribed pairs always gives a basis. Allow just choices with
even parity of the number of second labels. There are 2^(b−1) such
bases. Track parity with two states per subtree above the pairs.
Even when the global constraint couples every pair, each subtree
passes at most one label. In a uniform rank-b matroid the cut
separating half of the pairs from the rest has connectivity b for
even b. Thus the bound can be far smaller than sorting all the
[potentially live labels](../boundaries/BOUNDARY.md) of the whole matroid.

## A precise limit on using all bases

If the family contains **all** bases, the summary at a node with
labels A must contain every live label for the ordinary cut A,B.
Fix the inside order. List B in any order and let X run through
its successive prefixes. For each X consider the global order

    X, then A in its fixed order, then B − X.

The local part of its optimum is the greedy answer of (M/X)|A.
It must occur among the state winners at this node. Indeed take a
derivation of the global answer and replace the node's choice by
its state winner. Any strict improvement would give a better basis.

As X grows, these local answers decrease by inclusion by diminishing
returns. Their sizes r(A ∪ X) − r(X) fall by at most one per step.
Thus every label in the difference between the first and last answers
is the **only** difference of two state winners. All must be retained.
Their number is λ(A) = r(A)+r(B)−r(E).

In particular, on a balanced tree for the uniform matroid of rank n/2
with n a power of two, the list lengths sum to n log₂ n. With the
usual two-way merge each level even costs at least n/2 comparisons.
This is a limitation of eagerly merging the full summaries. It does
not apply to selection itself. Using a smaller candidate family or
deferring some comparisons is essential to this route.

## Checks

[Lean](../../LinearMatroid/ChoiceTree.lean) proves the split-label bound
and inheritance of first differences under disjoint combination.
The tree induction, application to priors and all-bases limitation are
written proofs. [Python](../../scripts/check_choice_tree.py) implements the merge
with a comparison callback. It checks all 40,320 orders on four
pairs, 1,000 random set systems against enumeration, and a parity
example with 8,192 labels without expanding its candidate family.
