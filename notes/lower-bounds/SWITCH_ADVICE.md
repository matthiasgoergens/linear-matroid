# A linear tradeoff between preliminary comparisons and extra advice

[One switch block](SWITCH_PRICES.md) needs a few bits beyond its
optimum basis to specify a list of comparison prices. Can we reuse
the bits across many blocks by spending the entire error and weight
budgets wherever convenient? **Even with this freedom, the extra
description can be linear in the ground set size.** The same holds
for sparse forecasts, even with unlimited prices.

Fix any budget constant C ≥ 1. There are simple connected binary
matroids on arbitrarily many n labels, with a promise on their
orders, for which the following holds. First make at most a adaptive
comparisons. Within each resulting leaf use either of the
[posterior prediction criteria](../exchanges/POSTERIOR_ROWS.md)
with slack d ≤ 3n/32 on every input.

* For the fractional product criterion, allow total weight Cn on
  each side. Limit **just one** of the vectors to a menu of at
  most 2^b choices per optimum basis per leaf.
* For the sorted row criterion, allow Cn nonblank forecasts per
  record. Limit the records to at most 2^b choices per optimum
  basis per leaf. The capacity budget can be arbitrarily large.

Then **a + b = Ω_C(n)**. Here b counts only the extra bits given
the answer and preliminary transcript. Even allowing randomised
preparation, the expected sum is linear on some fixed input if the
criteria always hold and b is a uniform bound. The slack exceeds
the 5n/64 target used for repair. This is a limitation on the
representation. The promised inputs have an easy linear solver.

## One fixed basis, many possible comparisons

Choose an odd constant K = 2k+1 ≥ 16320 · 400 C². Use t blocks
from [switch prices](SWITCH_PRICES.md#the-inputs), with independent
missing coordinates in {1,…,K}. Concatenate the orders. In each
block take the binary representation with private unit columns and
real columns having ones precisely at eligible jobs. After the
initial private columns are contracted the paired real columns
are the corresponding unit vectors. The same winner rule follows
for every subset of flips. Take a direct sum and append one
all-ones column, always last. Its fundamental circuit contains all
private columns. Every real column shares a circuit with a private
one, so this connects the matroid. All columns are distinct and
nonzero. The argument also works for the original direct sum of
transversal blocks without the extra column.

Each block has 2N labels and K edge-disjoint matchings of size
s > N/2. Thus n = 2Nt+1 and ts > (n−1)/4. Fix one private-first
order per coordinate word, with all within-pair orientations private
first. Every such order gives the **same** basis. Its ts selected
pairs are adjacent. Flipping any subset changes exactly those
comparisons and loses one winner per flip.

## Convert each leaf and menu entry into marks

Assume a ≤ n, since otherwise we are done. Mark every comparison
asked on the path. We can freely flip any subset of unmarked
selected pairs and stay in that leaf, even with adaptive preparation.

For a fractional list also mark all entries of weight at least
1/(48C). Use the private-first order on the menu-restricted side.
Flip every unmarked selected edge to obtain the other order.
Whatever the other vector is, the product sum is at most n/48.
This works in either direction because the slack is uniformly
bounded. The number of flips is at most

    3n/32 + n/48 = 11n/96 ≤ (n−1)/8 ≤ ts/2

for n ≥ 12. For sparse forecasts use the private-first order as
the truth q. Mark its forecast tests. Flipping every unmarked
selected edge gives a prediction p on which every forecast is
still true, since a forecast is a single comparison. Thus there
are at most 3n/32 flips, irrespective of prices.

In either case each leaf and menu entry marks at most
49 C² n ≤ 400 C² ts edges, and must mark at least half the selected
edges of any word it serves. The budget is global. Individual
blocks may have every comparison marked.

## A counting argument allowing arbitrary concentration

Fix one such marking. In each block call a symbol popular if at
least s/8 of its matching edges are marked. If the selected word
has P popular positions and g marked selected edges then

    ts/2 ≤ g ≤ (t−P)s/8 + Ps,     so P ≥ 3t/7.

Discard a block for this marking if more than K/255 symbols there
are popular. Each discarded block uses at least Ks/2040 marks
by edge disjointness. Our choice of K permits at most t/8 such
blocks. Thus at least t/4 positions still hit a popular symbol.

On a uniform independent word the probability of a retained hit
per position is at most 1/255. Give the marking score 256^h for
h retained hits. Each position multiplies expected score by at
most two. The mean is at most 2^t, whereas serving the word needs
at least 2^(2t). Each marking therefore serves at most a 2^(−t)
fraction of words. There are at most 2^(a+b) markings, proving
a+b ≥ t = Ω_C(n).

Equivalently, choose each next symbol to at most double the sum
of scores over all markings. This is the deterministic proof in
[SwitchAdvice.lean](../../LinearMatroid/SwitchAdvice.lean). It
checks the retained-hit arithmetic, the weighted choice by double
counting, the construction of a word and the exponential menu
bound. The reduction to marks and the matroid construction are
written proofs.

For randomised preparation fix the coins and count only leaves
at depth at most ⌊t/2⌋. If b ≤ t/4 the uniform probability of
stopping there is at most 2^(−t/4). Average over coins and then
over words to obtain a fixed word with expected linear cost.

## What remains possible

For fixed k the [deterministic discovery tree](SWITCH_PRICES.md#deterministic-discovery)
uses O(t log K) comparisons to reveal all matchings. Thereafter
unit weights on their edges suffice, with no extra advice. In
the row version forecast each selected pair's winning direction
from the basis, using singleton rows. Conversely, without any
preparation one can encode the local discovery paths in O(t log K)
bits. For products use the one-block vectors independently. For
rows forecast each discovery outcome and each selected pair's
orientation, charging capacity s to each discovery test and one
to each selected pair. A first divergence in a block pays for
all its misses. These are linear budgets for fixed K.

The constant in the lower bound depends strongly on C. The block
size grows exponentially in K. This construction rules out
sublinear extra advice uniformly over all matroids for any fixed
linear budget. It leaves room for the O(n)-bit records allowed
by the posterior theorem.
