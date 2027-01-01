# Guessing one parity buys an exact cut

[One bit of a random sum](CARRY_BIT.md) reaches full optimisation when the number of public colours grows arbitrarily slowly.

Colour exactly half the labels red at random, before comparing any
weights. Is the number of red winners odd? A small advantage on this
one bit already buys the **exact number of winners in any prescribed
subset**, even one chosen adversarially. It also separates the two
sides into independent optimisation problems.

Throughout, G is the minimum basis in a strict order with public tie
breaks. Structural computation is free. Write Y(S) = |G ∩ S| mod 2.
The following are equivalent for arbitrary matroids, or within any
class closed under direct sums.

1. For every prescribed T, compute |G ∩ T| exactly in expected O(n)
   comparisons on every order.
2. On even n and a uniform half S, guess Y(S) with probability
   at least 1/2 + ε in expected O(n) comparisons, for fixed ε > 0.
3. In the same experiment, at depth Cn, guess Y(S) with probability
   at least 1/2 + exp(−o(n)) for all sufficiently large even n.

The guarantees in 2 and 3 hold for every fixed order, averaging over
the revealed mask and private coins. Condition 3 implies a cost of
at most **2Cn** in 1. The converse implications use the exact count
and truncation by Markov's inequality (a cap of twice the expected
bound divided by ε loses at most ε/2 in success).

There is still a gap to [full optimisation](PAIR_PARITY.md). There
the bit uses products of memberships. Here it is linear over F₂.
An exact cut can leave two large unsolved components. For example
in a direct sum, a whole summand has known count even with no
comparisons.

## Why parity certifies the entire cut

Fix a transcript on which the parity is known without error. Every
linear extension of its comparisons gives the same parity. Adjacent
incomparable swaps connect all these extensions (bubble the desired
first element to the front and repeat). A swap changes at most one
winner, exchanging the two labels if it changes anything. Thus the
count changes by at most one and fixed parity forces fixed count.

More precisely, the [possible-exchange graph](../exchanges/SWAP_COMPONENTS.md)
has no edge across the cut. Every edge has a witnessing prefix and
two adjacent orders with a common continuation. A crossing edge
would flip parity. Conversely absence of crossing edges fixes the
count. We can read it by simulating any consistent order for free.
The component theorem gives ordinary matroids on the components
whose optima together give G. This argument applies to **exact**
leaves. A biased guess alone certifies nothing on a particular leaf.

## A sharp threshold on copies

Fix a matroid M on b ≥ 1 labels. Let Q be the minimum worst-order
expected cost to answer Y(S) exactly when each label enters S by an
independent fair coin. The cost averages over S and algorithm coins.
A deterministic strategy is a menu of exact trees indexed by S.
There are finitely many after pruning comparisons already determined
on the current path. Finite minimax identifies Q with the maximum,
over order distributions π, of the minimum mean cost of such a menu.

Take m copies in direct sum, N = mb even, with the copies in known
successive weight ranges and arbitrary internal orders. Reveal one
uniform half of the N labels. For a budget of cm comparisons,

* if c < Q, every strategy has some order with success at most
  1/2 + exp(−Ω(m));
* if c > Q, one strategy succeeds on every order with probability
  at least 1 − exp(−Ω(m)).

Constants here can depend on M and the gap. No assertion at equality.

For the upper side use independent minimax strategies on the copies
and XOR their answers. First use independent fair masks. The costs
are independent, bounded by b choose 2, with means at most Q.
Hoeffding bounds the probability of exceeding the budget. Conditioning
on exactly N/2 selected labels loses a factor at most N+1 since the
central binomial coefficient is maximal. Abort at the cap.

For the lower side choose a full-support π whose optimal exact menu
cost B exceeds c. Mixing a small amount of uniform noise into a
maximiser suffices by finiteness. Draw the orders independently from π.

For a fixed local mask S and t ≥ 0 define

    V_S(t) = max_tree E[exp(−t D) R],
    R = |E[(−1)^Y(S) given the leaf]|,

where D is the path length. Allow stopping anywhere. At zero the
maximum is one. Full support means **only exact trees** attain it.
Each tree contributes a finite sum of exponentials with nonnegative
coefficients. By finiteness, near zero the maximiser is exact, and
the best first derivative is minus the cheapest exact mean cost B_S.
Consequently under a fair mask

    V(t) = E_S V_S(t) = 1 − t B + O(t²).

Fix the masks and algorithm coins. Even a fully interleaved tree has

    E[exp(−t D_total) R_total] ≤ ∏ᵢ V_{Sᵢ}(t).

Indeed each transcript restricts each order separately, preserving
posterior independence. The absolute conditional bias of the XOR
is the product of local absolute biases. At a stop each is bounded
by its local continuation value. A comparison updates one coordinate
only, and its discounted mean continuation value is bounded by that
coordinate's old value by the definition of the maximum. Induct up
the tree. Comparisons between copies have known answers.

Average over independent masks and condition on a uniform half as
above. Removing the discount at depth cm bounds twice the advantage by

    (N+1) exp(t cm) V(t)^m.

For small fixed positive t the exponential rate tc + log V(t) is
negative. This proves the lower side by averaging over orders.

## From a random half to a prescribed set

Apply 3 to these direct sums with c = Cb and arbitrarily large even
m. The lower side forces Q ≤ Cb for **each** M, including odd b.
For prescribed T draw a fair mask P. Both P and P △ T have the
required fair marginal law. Run the exact minimax menu twice on the
same order. XOR gives Y(T), and the joint transcript fixes its exact
count by the swap argument. The expected cost is at most 2Cb.
This is an existence reduction. One can search the finite game
without weight comparisons. No efficient implementation is implied.

In fact the joint transcript separates all four cells of P and T.
For arbitrary matroids a prescribed partition of sizes nᵢ can be
separated recursively by binary prefix codes of lengths
ceil(log₂(n/nᵢ)), applying the cut algorithm only inside components
still spanning multiple parts. A label pays at most once per code
bit, giving expected cost at most

    2C Σᵢ nᵢ ceil(log₂(n/nᵢ)).

For a single requested subset of k labels one can instead cut once
and sort just those labels to recover all their memberships in
O(n + k log(k+1)) expected comparisons. This last claim needs no
closure of the class under component projection.

## Verification

[Lean](../../LinearMatroid/CutParity.lean) checks the XOR identity,
constructs legal scans with a common suffix from each witnessing
square, proves that fixed parity forbids crossing edges and derives
equality of the full counts. The existing [product induction](../../LinearMatroid/ShuffleGame.lean)
covers the algebra of interleaving for rational discounts using
unnormalised masses. Minimax, probability, calculus and the reduction
as a whole are written proofs.
