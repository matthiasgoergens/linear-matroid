# How many approximate answers can we afford to guess?

[Repeating a fixed block](PRODUCT_ROWS.md) raises the tolerance to n/12 mistakes and allows exponentially many guesses with exponentially small excess success.

Consider the [one-bit game](LAST_BIT.md) on K = 2^(Ln) public orders
with one uniform hidden row. Fix any positive constant C and put

    s = floor(C n / log₂(2n)),       M = 2^s.

If expected linear optimisation fails, there are arbitrarily large
tables for each fixed positive integer L with this property. For
**every** comparison tree of depth d ≤ Ln giving a list of at most
m ≤ M arbitrary membership masks per leaf,

    Pr[some mask has at most s wrong bits] ≤ m 2^d / K + o(1).      (1)

The error term is uniform in the tree, d and m. The same tables have
the [small projection property](ROW_PROJECTIONS.md). In fact each
leaf's list can be replaced by as many row IDs, losing o(1) success
probability in total. This holds also at mean comparison cost O_L(n)
with a fixed implicit constant.

**A test for linearity.** Give up h comparisons in exchange for 2^h
guesses, for any 0 ≤ h ≤ s. At depth Ln−1−h, success bounded above
half by a positive constant on every sufficiently large table for
one L would prove expected linearity. This includes h = 0 with a
larger tolerance than before. Conversely linearity supplies 99%
success with one exact guess for some L even at h = s, by truncation
and fixing coins. We make no claim that half is attainable on the
hypothetical hard tables.

## A separate target without tables

Here is a sufficient and necessary condition of independent interest.
On every matroid with **any known prior** on orders, use O(n) expected
comparisons to give a list of at most M masks. It suffices that with
some fixed positive probability at least one mask is within s bits
of the optimum. The constants must be uniform, but we can choose C.
We never need to say which mask is good or when the list succeeds.

Use the pre-sampling laws Q from [the cutoff proof](TABLE_CUTOFF.md#keep-the-local-price-after-discarding-exceptional-orders)
under the hypothesis that linearity fails. Its inequality (6) says
that a strategy of mean cost O(n) under Q that reports a full mask
or abstains has

    E[1_report (1 − 12 e)] ≤ o(1),                                (2)

where e is the fraction of wrong bits. This is just the reward
inequality divided by n. It applies to any fixed constant in O(n).

First consider a single proposed mask produced in O(n) mean
comparisons. Draw t labels uniformly with replacement using fresh
coins. For each, compare it against every other label. The rank
increment over its cheaper predecessors gives the true bit. Report
the entire proposal only if all checks pass. We spend at most tn
more comparisons. For each fixed t, writing p = Pr[e ≤ 1/48],

    o(1) ≥ E[(1−12e)(1−e)^t]
         ≥ (3/4) p (47/48)^t − 11 (11/12)^t.

Indeed a negative contribution needs e > 1/12. Abstentions before
testing count as neither success nor loss. Taking the limsup in n
and then letting t grow gives p = o(1), since 44/47 < 1. There
is no need for a growing number of checks in the cost hypothesis.

Now convert each submitted mask to its nearest basis in Hamming
distance, using free structural search. On success one centre is
within 2s bits, hence s exchanges. Use [fractional probes](FRACTIONAL_PROBES.md)
with radius s and sample size ceil(D n / log₂(2n)), for a sufficiently
large constant D depending only on C. For large n this fits and costs
O_D(n) comparisons. A near centre survives and the exchange diameter
is at most

    32 (log₂(2n)/D) (2s+1).

Twice this plus 2s is below n/48 for large enough D and n. Return
any survivor, abstaining if empty. Thus even **list** success has
probability o(1) on Q. This proves sufficiency by contradiction.
Necessity follows by using an exact algorithm. The same proof works
with any fixed constant multiples in both s and log₂ M.

## From the prior to uniform rows

We give details because the menu here can be much larger than the
polynomial cutoff in the earlier proof. In each cell S of comparison
outcomes with positive Q mass, call a basis heavy if its conditional
ball of radius 2s bits has mass at least M^(-12). A maximal family
of heavy bases separated by more than 4s bits has size at most M^12
by disjointness. Its 4s balls cover all heavy answers. By the
preceding prior bound with constant 12C, after **any** O_L(n) mean
experiment the answer is heavy in its terminal cell with probability
o(1). The family is chosen from Q and the cell alone.

Draw the K independent rows as in the projection proof. In addition
to the previous tests require the following simultaneously for all
cells with empirical count a ≥ M².

* Conditional heavy fractions agree with Q to within 1/n. So do
  fractions of light answers covered to radius s by **each** list
  of at most M masks. Given the indices landing in the cell, their
  orders are independent with its Q conditional law. The deviation
  probability per test is at most 2 exp(−2a/n²). There are at most
  3^(n²) cells and (2^n+1)^M padded lists, so the union bound tends
  to zero.
* If a < M⁴ there are fewer than j = ceil(a/n) disjoint pairs of
  light rows whose answers differ on at most 2s bits. For specified
  disjoint pairs expose the first row of each and use lightness.
  Failure probability is at most a^(2j) M^(−12j) ≤ M^(−4j).
  Again the union bound over cells tends to zero.

Fix a table passing all tests. As in [the pruning argument](LAST_BIT.md#3-stop-at-the-first-small-cell),
stop on first falling below M⁴ rows or at an earlier leaf. The
pruned tree has O_L(n) mean cost under Q since its internal node
masses transfer by the earlier relative concentration result.
A jump to below M² has probability at most 2/M² per internal visit,
so costs o(1) in total probability. The heavy fraction on all other
stops combined is o(1) by transfer and the prior bound.

On a leaf with at least M⁴ rows, a mask covering any light answer
covers only answers within 2s of it. Thus a list covers at most
M M^(−12) conditional Q mass of light answers. Transfer adds 1/n.
Discard all successes there. At each remaining stop assign every
successful light row to one witnessing mask in its final leaf.
Pair rows sharing a leaf and assigned mask, leaving at most one
per mask. These pairs are disjoint across the entire suffix. Discard
both endpoints of each pair, losing at most 2a/n rows at this stop.
Name the remaining rows in the corresponding leaves. Total loss is
o(K), proving the relabelling and hence (1) by binary leaf counting.
For random coins use the pruned random experiment under Q and average
the simultaneous bounds as in the one-bit proof.

[Lean](../../LinearMatroid/MenuRows.lean) checks the per-input payoff
inequality and extracts disjoint pairs from arbitrary comparison trees
with bounded output lists. The probabilistic arguments, menu search
and asymptotic consequences are written proofs.
