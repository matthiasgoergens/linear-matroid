# A public list of orders suffices to decide linearity

Take one known n-label matroid and a public finite list of strict orders
of its labels. Repetitions are allowed. Repeat the list k times, shuffle
uniformly, and deal one hidden order to each of m numbered copies of
the matroid. **The solver knows the exact inventory.** It can compare
any two labels within a copy and switch copies at any time. Equivalently
take the direct sum with the copies in disjoint, publicly ordered weight
ranges. Write N = mn.

**Dichotomy (written proof).** Exactly one of the following holds.

* Exact Las Vegas optimisation takes expected O(n) comparisons on
  every input. For one absolute constant C, every list and every k then
  admit a deterministic tree using at most CN comparisons and getting
  **every** membership bit right on at least half the shuffles.
* For every constant C > 0 there is a fixed matroid and list such that
  **every** tree of depth at most CN has probability at most exp(−δm)
  of getting even **five sixths** of the N membership bits right,
  for all sufficiently large k. Here δ > 0 can depend on C and the list.
  Random coins, infeasible masks and unequal effort across copies are allowed.

So a way to prove linearity is to beat exponential decay, even just along
a subsequence of k for each list. For example, success on one shuffle
in a million, or with probability exp(−√m), suffices for the five-sixths
target. The constant C must be uniform. For a disproof it suffices to
force success below half for exact answers for some inventory at each C.
No restriction on the lengths of the lists is claimed.

The first implication uses Markov's inequality, cutting off the exact
algorithm on the direct sum at twice its mean bound and fixing coins
for the shuffle distribution. Here is why there is no intermediate case.

**Free hints.** We may even allow an omniscient helper to send o(m)
bits about the deal before comparisons, for each fixed list as m grows.
Guess the message uniformly after padding to its maximum length. The
loss is only a factor exp(o(m)). Equivalently a menu of exp(o(m))
trees may count a shuffle as solved if *any* tree gets five sixths
right. No procedure for recognising which tree succeeded is needed.
For example the helper can give the full hidden orders on any o(m)
copies, including their locations. Choosing h such locations takes
at most log₂ binom(m,h) + 1 bits, which is o(m) for h = o(m), and
the alphabet of orders is fixed. Naming a positive fraction of the
copies this way generally exceeds the allowance.

## Knowing the counts cannot lower the asymptotic price

Fix the list. Let π be its empirical distribution and λ a positive
integer. Charge a comparison one unit and each wrong membership bit λ
units. Let b be the minimum expected charge of a deterministic tree
on **one** draw from π. All comparisons with predetermined outcomes
can be pruned, so we optimise over a finite family.

For any ε > 0 the probability of total charge at most m(b−ε) on
the shuffle is exponentially small in m. Conversely the single-copy
minimiser run separately on each copy costs **exactly** mb on every
shuffle, since its charge is a function of the order. Thus this price
has an operational meaning even for solvers willing to fail often.

First deal independently from π, ignoring counts. For 0 < q < 1
let V(q) be the greatest expected q to the power of the charge on
one draw. For a possible local transcript s use the same optimisation
with unnormalised masses restricted to s and charge only future work.
Stopping with a mask earns the sum over consistent orders of their
masses times q raised to λ times the mask error. Take the largest such
sum as the stop value. For a split the alternative is

    q (V_left(q) + V_right(q)).

Maximise over stopping and all splits. Zero-mass states have value zero.

For m independent copies the best discounted value is V(q)^m.
At a fixed path the constraints factor by copy, even for adaptive
interleaving. At a leaf, maximising the discounted reward factors since
errors add and we may choose an arbitrary mask per copy. At a comparison,
multiply the displayed inequality for one coordinate by the nonnegative
values for the unchanged coordinates. Induction bounds every tree by
the product, and solving separately attains it. This argument also bounds
a tree designed specifically for a promised inventory. Complete it
arbitrarily on impossible histories. Randomised trees obey the same bound
by averaging.

As t decreases to zero,

    V(exp(−t)) = 1 − tb + O(t²).

Indeed each pruned tree has this expansion with its own mean charge,
and there are finitely many. Fix t small enough that
V(exp(−t)) ≤ exp(−t(b−ε/2)). Markov's inequality applied to the
discounted charge bounds the independent probability of charge at most
m(b−ε) by exp(−tεm/2).

Now condition on exactly the public counts. If π has s atoms, these
counts have probability at least (m+1)^(−s). They are a mode of the
multinomial law. Moving one count from an overfull i to an underfull j
multiplies probability by (aᵢ/(aⱼ+1))(πⱼ/πᵢ) ≥ 1 for counts a.
There are at most (m+1)^s count vectors. Conditioning gives precisely
the uniform shuffle and costs only this polynomial factor for a fixed
list. This proves the price claim. Applying independence directly
**after** revealing the counts would be unjustified.

## From five sixths to exact optimisation

Suppose some C beats exponential decay for all lists. Fix an integer
λ with C/λ ≤ 0.174 − 1/6. The price claim forces

    b ≤ (C + λ/6)n

for every rational prior, since success at depth CN gives at most
that charge per copy on average over the copies. The minimum of finitely
many linear functions of π is continuous, so this holds for all priors.
Finite minimax gives a mixture of single-copy trees with this expected
charge on every order. Hence its expected comparisons are O(n) and
its expected Hamming error is at most 0.174n. Apply
[ticket repair](../repair/TICKET_REPLAY.md) on every requested minor.

Equivalently, if exact linearity fails, at each C some rational prior
has a strict gap above the displayed price, giving the second case.
This reduction addresses comparison complexity. Computing the best tree
or even reading the inventory can be expensive.

[Lean](../../LinearMatroid/ShuffleGame.lean) checks the product upper bound
for arbitrary interleaving given the single-coordinate inequalities and
multiplicative stopping rewards, with rational values. One can take q
rational arbitrarily close to one. The probabilistic interpretation,
asymptotic estimates, minimax and repair composition are written arguments.
For a complementary test using partial guesses see [the stopping game](STOP_GAME.md).
