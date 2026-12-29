# One comparison short, with a linear allowance for mistakes

[Larger groups](GROUP_ROWS.md) raise the one-bit error allowance to 11.55% and approach the full repair threshold with a constant number of bits saved.

Suppose someone hands you a table of possible weight orders.
You can always spend comparisons trying to identify the row. Can you
save even **one bit** by asking only for an approximate optimum?

Here is a version that would decide the general expected comparison
problem. It strengthens the [menu test](MENU_ROWS.md) from a sublinear
to a linear number of mistakes. It also makes the excess success
probability exponentially small. The trick is to repeat the matroid
**before** sampling the public table.

Fix any constant 0 < ε < 1, say 1%. For a positive integer L use
n labels and K = 2^(Ln) distinct public orders. Require that the
order on **any** ⌈εn⌉ labels identifies the row. The hidden row is
uniform. You may inspect the entire table for free. The only paid
questions compare two labels in the hidden order.

**Dichotomy.** Exactly one of the following holds.

* There is an exact Las Vegas algorithm using expected O(n) comparisons
  on every order. For some L, on every such table a deterministic tree
  of depth Ln−1 then gets every membership bit right with probability
  at least 0.99.
* For **each** L there is a single fixed finite matroid A and constants
  γ,c > 0 such that for every sufficiently large number of copies of A
  there is such a table on their direct sum. Each copy occupies its own
  public consecutive weight range. Simultaneously for all depths d ≤ Ln
  and all lists of at most m ≤ 2^(γn) arbitrary masks per leaf,

      Pr[at least one mask makes ≤ n/12 mistakes] ≤ m 2^d / K + 2^(−cn).   (1)

  This includes adaptive trees chosen after seeing the table, with
  arbitrary interleaving of copies and private coins. Constants and
  the size of A can depend on L and ε.

So with d = Ln−1 and one guess, any fixed advantage above 1/2
uniformly for one L would prove linearity. Even an advantage of
1/n would do. One may instead give up h more comparisons for 2^h
guesses, for example h = ⌊√n⌋. The solver need never recognise success.
The 1/2 comes from counting leaves for **row identification**. We do
not claim that success near 1/2 is attainable.

The first implication is truncation, Markov's inequality and fixing
coins. We prove the second assuming failure of linearity.

## A single hard block with diffuse orders

Take the [local record](LOCAL_RECORD.md) with comparison price a
arbitrarily small. On its b labels and prior π, every tree has

    E[wrong bits + a comparisons] ≥ 0.1735 b.

We need a prior Q on this same block with the right side weakened to
0.172 b, but with probability at most 2^(−Hb) of agreeing with any
fixed order on **some** ⌈εb/2⌉ labels. Fix H = 10(L+1)/ε.

Use the [common subsequence removal](ROW_PROJECTIONS.md#separate-all-suborders)
with fixed threshold ε/2. Repeatedly remove the neighbourhood of any
order containing more than 2^(−Hb) original mass still present. There
are at most 2^(Hb) centres. The cited chain recovery and sandwich
certify Ω_ε(b) labels on their union with O_(H,ε)(b) comparisons.
By the local record certificate inequality the total removed mass
ρ is O_(H,ε)(a). Start with H+1 in this procedure so that conditioning
on the retained part gives the claimed H. Here and below b can be
taken arbitrarily large.

To check the price after conditioning, a tree beating 0.172 b on Q
could be stopped after ⌈1000 b/a⌉ comparisons, with any fallback mask.
This adds at most 0.000172 b to mean charge on Q by Markov. On the
removed part even the worst charge is at most 1002 b. Complete missing
branches by immediate guesses. For sufficiently small a this contradicts
the original price. Choose a also satisfying aL < 0.001 and now
**freeze the block**, including a, b and Q.

## Amplify before revealing the table

Deal r independent orders from Q in public block order, giving law P
on n = rb labels. Every depth-Ln tree with one output mask satisfies

    Pr_P[at most n/6 mistakes] ≤ 2^(−κn)                         (2)

for some fixed κ > 0. Indeed the charge on success is below 0.168 n.
Use the [discounted product argument](SHUFFLED_LIST.md#knowing-the-counts-cannot-lower-the-asymptotic-price)
without conditioning on counts. On one block the maximum expected
exp(−t charge) is at most exp(−0.170 bt) for sufficiently small fixed
t > 0, by the mean bound and finiteness after pruning. On r blocks
the maximum is at most its r-th power since each informative comparison
splits just one block and terminal rewards multiply. Markov gives (2).
The number κ may be extremely small.

Draw K independent rows from P. For two rows to agree on ⌈εn⌉ labels,
at least εr/2 blocks must agree on at least ⌈εb/2⌉ labels each.
Condition on the first row. A union bound gives at most
2^r 2^(−Hb εr/2) for this event. Even summing over K² pairs gives
o(1). This ensures the promised projection property and distinctness.

## Make the bound uniform over table-dependent trees

Put M = 2^⌊γn⌋ with 20γ < min(κ,L). A cell specifies any conjunction
of comparison outcomes. Call it bad if under P conditional on this
cell some mask is within n/6 bits of the answer with probability
greater than M^(−12). Ignore zero-mass cells. **Any** depth-Ln tree
has total P mass of bad terminal cells at most M^12 2^(−κn), by
reporting the best mask there in (2). This also applies to every
pruning of every tree.

The following events hold simultaneously with probability tending
to one over the table. Write u for the number of rows in a cell.

1. When u ≥ M², u/K ≤ 2 P(cell). This follows from the binomial
   upper tail, with failure exp(−Ω(M²)) per cell.
2. In every nonbad cell with u ≥ M⁴, each mask covers at most
   u/M² rows at radius n/12. Conditional on the indices in the cell,
   the rows there are independent conditional draws. The mean count
   is at most u/M^12, so the binomial tail is exp(−Ω(M²)) or smaller.
3. In every nonbad cell with M² ≤ u < M⁴ there are fewer than
   j = ⌈u/M⌉ disjoint pairs of rows whose answers are within n/6 bits.
   For specified pairs expose the first row of each. Each second row
   has conditional probability at most M^(−12) of being close.
   The union bound is u^(2j) M^(−12j) ≤ M^(−4j).

There are at most 3^(n²) cells and 2^n masks, so the bounds suffice.
Fix a table passing all tests. For arbitrary d ≤ Ln and m ≤ M stop
the given tree at the first node with fewer than M⁴ rows or at an
earlier leaf. Charge the following losses as fractions of the table.

* Stops below M² cost at most 2Ln/M², since each internal visit
  risks a jump there on at most two branches of relative size M^(−2).
* All other bad stops cost at most 2 M^12 2^(−κn) by test 1 and (2)
  applied to this pruned tree.
* At large nonbad leaves test 2 bounds success by 1/M conditionally.
* At intermediate nonbad stops restore the whole suffix tree. In
  each final leaf assign each successful row to one witnessing mask
  and pair rows assigned to the same mask. Each pair is within n/6
  by the triangle inequality. Test 3 bounds the total paired rows
  across the suffix by 2u/M. At most m rows per final leaf remain.

Hence success is at most m 2^d/K plus 2Ln/M² + 2 M^12 2^(−κn) + 2/M.
This gives (1) with a smaller c and, to absorb the floor in M, a smaller γ.

The fixed block is important. Sorting each copy has linear total
cost for that block, with a constant depending on L. The obstruction
would be the lack of **one** constant for all blocks. Nothing here
constructs a hard block unconditionally.

[Lean](../../LinearMatroid/ProductRows.lean) proves the count transfer
through arbitrary cuts of the tree with the stated exceptional,
sparse and diffuse cases, using [menu pairing](../../LinearMatroid/MenuRows.lean).
Take D = M/2 in that lemma. The [discounted product inequality](../../LinearMatroid/ShuffleGame.lean)
is also formalised. The prior construction, probability estimates
and asymptotic dichotomy are written proofs.
