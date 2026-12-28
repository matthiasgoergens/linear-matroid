# Pricing comparisons by the area they save

For [prefix repair](../repair/PREFIX_REPAIR.md) a basis B costs an expected
O(n + area) comparisons on any order π, where area is the sum
of its deficits on the n nonempty cheap prefixes. The [two-prefix
bound](IDEAL_POLAR.md) estimates that parameter by protecting each
possible prefix separately. Here is the exact objective using all
prefixes of the same order together.

## One greedy solve with artificial prices

Fix any posterior law on orders and let cₓ be the **mean position**
of x, starting at one. For any price vector c write F(c) for the
minimum sum over bases. Let π also denote the vector of positions.
The least possible expected area before another observation is

    A = F(E π) − E F(π).

Indeed area is the difference of position sums. Use greedy with the
mean positions, which are known numbers under the posterior. It costs
no hidden comparisons. Randomising the choice of basis cannot improve
this posterior average.

Equivalently apply [ideal uncrossing](IDEAL_POLAR.md) to the law of
the first j elements for a uniform j from 1 to n, independent of π.
The inclusion probabilities are (n+1−cₓ)/n. The mean deficit L in
that proof is A/n. Thus the exact **worst-order expected area** of
the best random starting basis is n times the maximum of L over just
these laws, by finite minimax. For instance a single independent pair
of parallel labels and n−2 coloops in a fixed order ahead of them
has V = 1/2 but worst-order expected area only 1/2, rather than n/2.

## Value of a query

Let T be any comparison experiment, including its coins in the
transcript. Write cᵗ for the conditional mean vector at t. Its exact
expected saving is

    G(T) = F(c) − E F(cᵀ) = E [cᵀ(B) − F(cᵀ)],

where B is the initial mean-position optimum and cᵗ(B) is the sum on
B. This uses only the conditional mean vectors. In particular no
knowledge of the distribution of the true basis is needed to price
a query. Conditional position means of *all* labels can change.
Savings are nonnegative and telescope along an adaptive tree.

For two branches with probabilities p and q and posterior optima X,Y,

    G ≤ min(p (cˣ(Y) − cˣ(X)), q (cʸ(X) − cʸ(Y))).

Play Y or X unconditionally to get the two bounds. Here the superscripts
name the branches. Equality with zero occurs exactly when some basis
is optimal simultaneously in all positive-probability branches, by
the nonnegative regret formula.

No positive-area posterior is completely stuck at depth one. For
each possible exchange b → x from B compare those two elements.
On the outcome x before b, even just swapping the two gives expected
saving at least the unconditional E[(π_b−π_x)₊], including the branch
probability. Summed over the exchanges, these lower bounds total at
least A. Indeed on each order the differing elements of B and its
optimum admit a bijection by feasible individual exchanges at B.
For Hall, any subset of incoming labels is spanned by the common
basis labels and its outgoing neighbours, so independence gives the
neighbour bound. Sum the signed position differences on the matching
and then drop negative terms. Thus some comparison saves A/e or more
for e feasible exchanges. This estimate alone is far too weak for
linear cost.

## A target for the general conjecture

It suffices that for every prior there is a comparison experiment
of expected cost O(n) leaving expected posterior area O(n).
This is also necessary by solving exactly. For sufficiency, sample
no new order. At the reached leaf choose the mean-position basis
and run fresh Las Vegas prefix repair. This works even on orders
of prior probability zero by using any basis at unreachable leaves.
Prune repeated tests and supply a correct fallback where needed.
Finite minimax then gives the worst-input expected comparison claim.

In the other direction a hypothetical hard prior sequence of
superlinear optimal cost per input forces every expected O(n)
experiment to leave expected posterior area ω(n). Equivalently,
the expected **sum over all levels** of the mean defects in the
uncrossing process for the posterior random prefix must diverge.
The initial mean defect alone need not diverge, by the padded
graphic example. A large area can also be easy to repair, so this
is only a necessary condition for hardness.

[Lean](../../LinearMatroid/IdealPolar.lean) checks the binary split and
telescoping arithmetic with unnormalised integer masses. The
posterior interpretation, exchange argument and minimax application
are mathematical proofs here.
