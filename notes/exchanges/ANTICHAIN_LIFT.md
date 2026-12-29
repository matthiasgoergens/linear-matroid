# Local optima on overlapping connected antichains determine the answer

[Distance under overlapping splits](OVERLAP_DISTANCE.md) charges each changed global winner to a distinct local change for interval orders.

Fix a known matroid M and a partial order P of strict comparisons.
Use the [maximal connected antichains](CONNECTED_ANTICHAIN.md) of P.
For each such A choose any ideal I making all its members available.
The matroid N(A) = (M/I)|A is independent of this choice.

**Theorem.** Given just the minimum basis of each N(A) on the actual
weights, we can find the global minimum basis without another weight
comparison. The local answers can disagree on shared labels. No
intersection size bound or tree structure is required.

The point is to cover individual **witnesses** of an exchange.
Knowing that a pair can swap somewhere in a local problem is weaker
than knowing it can swap at the specific prefix in question.

## Decoding

Add to P the fundamental inequalities of all reported bases. In each
local problem put every winner before every outsider exchangeable
with it. This characterises exactly the orders giving that answer,
by greedy optimality. The actual order satisfies all the constraints.

Take any linear extension and run greedy for free. To prove this works,
connect any two extensions by adjacent incomparable swaps. Suppose
swapping x,y after prefix S changes the answer. Then x,y are parallel
nonloops over S. The lifting lemma below gives some A containing both
where x,y are parallel nonloops in N(A) after S ∩ A. The restricted
orders differ by that same adjacent swap, changing the local optimum.
This contradicts the added inequalities.

The proof also works for any collection of local problems which
covers all the witnesses in this sense. Already comparable pairs
can be ignored. The local solvers need only return bases, with no
ordering of winners or losers.

## Lifting a witness

Fix S,x,y as above. For an antichain A let D(A) be the context
closest to S. It includes every strict predecessor of A, excludes
A and its successors, and otherwise agrees with S. Explicitly,

    D(A) = pred(A) ∪ (S − ↑A),

where the upward closure includes A. This is an ideal, since both
terms are ideals. Every context has the prescribed inclusions and
exclusions, so this minimises symmetric difference uniquely.

Maintain A containing x,y such that N = (M/D(A))|A is connected
and the pair still exchanges in N after S ∩ A. Start with {x,y},
whose closest context is S. Choose a largest A satisfying this
invariant. We claim it is a maximal connected antichain.

Write D = D(A). If the restriction on A is the same in all contexts,
no larger connected antichain can contain A. Indeed if A ∪ R were
connected at I with R nonempty and disjoint from A, then I and I ∪ R
would both be contexts for A. Equality of the two ranks of A means
the ranks of A and R add in the connected restriction, impossible.

Otherwise choose a context J giving a different matroid on A,
minimising |J △ D|. We need to add a whole boundary at once.
A single move along a path to J could lose the closest-context
invariant when earlier moves are forgotten. Put

    U = J − D,    V = D − J,
    F = maximal elements of U,    H = minimal elements of V,
    B = F ∪ H,    K = J − F.

Here B is nonempty. Every element of U ∪ V is incomparable with
A, and U and V are mutually incomparable by ideality. F consists
of maximal elements of J, and all strict predecessors of H lie
in J and outside F. Thus K is a context for A ∪ B.

**K is exactly D(A ∪ B).** Every element of U − F is below F
and every element of V − H is above H. These changes from D are
therefore forced, as is exclusion of B. Elsewhere K agrees with D,
which already made only forced changes from S. Moreover S ∩ B = H,
since D agrees with S on labels incomparable with A.

In the matroid L = (M/K)|(A ∪ B), contracting F and deleting H
gives the changed restriction at J. Reversing any single one of
these choices gives the old matroid N on A by minimality. So does
reversing all choices together, since K ∪ H is strictly closer to D.
Consequently A lies in one component of L. Every b in B must join
that component, since otherwise switching the choice at b could
not change the minor on A. Thus L is connected.

Finally, the prefix S ∩ (A ∪ B) uses exactly H on the new labels.
It therefore tests x,y in the old matroid N after S ∩ A, preserving
the exchange. This contradicts largest size and proves the claim.

## Cost and a limitation

We can run the solvers independently. With the
[general rate](../general/FUTURE_TREES.md), the additional expected
comparison count is at most a constant times

    Σ_A |A| (1 + log* |A|) log₂(2 + 2 log* |A|).

Any faster special solver can replace a term. For example, if all
maximal local matroids are uniform and their total size is O(n),
independent selections and the decoder suffice in linear comparisons.
The same conclusion holds with any mix of uniformly linear solvers.
An expected linear preparation with expected linear total bill would
settle the conjecture.

The volume parameter can be enormous even on easy inputs. In the
uniform rank-m matroid on 2m labels, compare m disjoint pairs.
Take one label per pair, including j upper endpoints. Its context
contracts exactly the j corresponding lower endpoints. For
0 < j < m the local restriction is uniform of rank m−j on m
labels and connected. These are 2^m−2 maximal connected antichains.
The original problem needs only one selection. This is a limitation
of summing the separate costs, with no lower bound on joint solution.

[Lean](../../LinearMatroid/AntichainLift.lean) checks that a change
on a face links the toggled label to A and that the connected
enlargement preserves the exchange given the restored local tests.
The closest-context construction, maximality and decoding argument
above are written proofs. [The checker](../../scripts/check_maximal_antichain.py)
tests every exchange witness and every local-answer vector on its
finite binary examples.
