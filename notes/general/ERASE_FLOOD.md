# Can we skip the earlier passes?

[The flood decoder](FLOOD.md) uses several passes at each split.
Here is a one-pass version with a distribution-sensitive guarantee.
Its key property holds for **every order distribution**. If many of
the comparisons we wanted are still unknown, the probe replies on
those very rows must be unusually predictable from the other replies.

Write H = 1 + log* n and c = ⌈log₂(16H)⌉, fixed for the entire solve.
With free unweighted computation the following bounds hold for exact
optimisation.

* Every fixed order costs expected O(n H c²) comparisons.
* Under a given prior, the cost is O((n + D) H c) in expectation.
  D is the cumulative conditional total correlation in bits of
  coarse anchor replies within each split, defined below. Bounded
  dependence in the sense D = O(n) saves one factor c.
* A second version charges dependence only on the rows we failed
  to resolve. A further version allows arbitrary dependence within
  groups of fixed bounded size.

These are written bounds. They leave open whether one pass suffices
on arbitrary inputs. No prior on weights is needed for correctness.
For the distributional algorithm take a known rational distribution
on strict orders. All posteriors can be calculated by free enumeration.

## The public algorithm

At an exact call of size s try the following prediction once. Use
the candidate search, sampled anchors and recursive prediction tree
of [FLOOD](FLOOD.md), with just one change to the probes. Stop at
the larger of a sufficiently large absolute cutoff and 2^(1024c).
Sorting these leaves costs O(sc) comparisons. For nonleaves of size
m put L = ⌈log₂ m⌉, block cap L³ and anchor rate 1/L as before.

Given the public history through the sorted sample, the **slot** of
each nonanchor is the number of cheaper anchors. Before probing any
rows, partition each row's possible slots into consecutive bins.
Use its posterior marginal law. Isolate every atom heavier than
2^(−b) and greedily pack each remaining run from the left up to
mass 2^(−b) per bin, where b = 65536c. Include zero-mass slots.
Any two consecutive bins have combined mass above the cap, giving
O(2^b) bins. Binary search learns each bin in O(b) comparisons
with anchors. The bin determines the entire search transcript.
On histories of prior probability zero use any fixed slot laws.

At each split record the size of the chosen minimum crossing cover
plus the number of skipped candidate triggers. Sum these numbers
over the prediction tree to get F. By [SEAL §4](SEAL.md#4-choose-a-partition-we-can-actually-use)
this **observable** number bounds the actual misses.

* If 96F ≤ s use the prediction in [PREDICT](../repair/PREDICT.md).
* Otherwise abandon this attempt and solve this exact call by
  ordinary [FLOOD](FLOOD.md) with independent coins.

All recursive exact calls of PREDICT use the same rule. For each
fixed order, conditional on entry and the attempted prediction,
expected child volume is at most 31s/32, including zero children
on fallback. Thus expected total attempted size is at most 32n.
An attempt costs expected O(s H c) and fallback costs expected
O(s H c²). This proves the first claim. A dummy prior works too.

## What can we erase?

Fix the entry history to one attempt. At each nonleaf, take the
hidden plan and true forecasts of FLOOD §§1–2. Mark a row unresolved
if its positive forecast t cuts its bin, meaning the bin contains
slots on both sides of the test slot ≥ t. Anchor rows and blanks
are always resolved. Ignore extra inferences from other rows.
Let U denote the set of unresolved rows at this node.

**Erase the replies on U.** Send the true local basis, the header,
the mask U, a mask of geometric exceptions and the two degree lists
of FLOOD §3 for the bad outsiders (outsiders in either mask).
For a good outsider use its bin's left endpoint as stamp, or its
position minus one for an anchor. For the omitted rows use zero.

The stamp test still works. A good internal outsider is at or
before the block's last anchor. A crossing outsider whose forecast
is resolved has a lower bound at least the forecast. Hence the flood
recovers all blocks without looking at any erased reply. It recovers
the forecasts too. **The erased bin is exactly the bin containing
slot t** since it straddles t. It has marginal mass at most 2^(−b)
since it contains at least two slots. This argument includes erased
winners. All public choices downstream can now be replayed.

## The mass calculation

Over the attempt let V be nonleaf volume, R the sum of |U|, T the
number of geometric exceptions plus candidate skips, and J the
number of changed basis bits on descent. As in FLOOD §§4–5,

    V ≤ 4Hs,     F ≤ R + T,     J ≤ 2F,     1024c E T ≤ s.

For the last inequality, each nonleaf contributes at most 2m/L²
in conditional expectation given the true order and entry there.
Along a path L at least halves and stays above 1024c.

Let P be the true law of the public attempt transcript, conditional
on entry. At each nonleaf let P₀ denote the conditional joint law
of the bin vector given the history through the sorted anchors.
Let Q use the same conditional kernels for samples and their orders,
but substitute the product of the marginal bin laws for P₀ at each
node. Extend kernels arbitrarily outside the support. By factoring
path probabilities,

    d = KL(P || Q) = E Σ_nodes KL(P₀ || ∏ᵢ P₀ᵢ).

D in the theorem is the expected sum of these entry-dependent d's
over attempted exact calls. Only dependence **within** a batch is
charged. The posteriors use all earlier public answers, including
earlier siblings. They do not condition on the hidden messages.

Construct a subprobability W on public transcripts by a decoding
experiment. Pay s initial basis bits and the fixed headers of FLOOD.
Before reading bin replies at a node draw its two masks, receiving
mask and winner counts by the sparse code with p = 2^(−c). Draw
the unerased bins from their product law and reconstruct the rest.
On descent flip each retained basis bit independently at rate p.
Keep pending siblings' bits unchanged. Use the same sample and
anchor-order kernels as Q. Discard malformed decodings. This
generates total mass at most one, even though the next problem is
chosen using the decoded replies.

For any realisation the true message contributes to W. Its cost A
in bits is at most

    s + 8 Σ m/L² + 10pV + 3c(R+T) + cJ
    ≤ 5s + 3c(R+T) + cJ.

Indeed the two exception masks have at most R+T ones together,
the receiving mask and counts each add at most R+T, and the four
streams and patches cost at most 2p per coordinate each for their
zero factors. The erased factors save at least bR bits. Pointwise,

    log₂(W/Q) ≥ bR − A.

There need not be a unique witness for a public transcript. The
inequality holds for each witness separately. Taking expectations
and using E log₂(W/P) ≤ 0 gives

    65536c E R ≤ d + 5s + 3c E(R+T) + c E J.
    c s Pr[abort] ≤ 96c E(R+T) ≤ s + d.

Thus the expected fallback bill is O((s+d) H c). Summing over
attempts proves the second claim. The decoder is only an analysis
device. No step of the algorithm receives a true basis.

## Charge only the missing replies

In W draw the unerased vector from its **joint marginal** under P₀,
for the specified mask. This marginal sums over the erased coordinates.
Do not condition on the event that this mask was chosen by the true
witness. Dividing now by P instead of Q gives, for bin vector X,

    I = Σ_nodes −log₂ P₀(X_U | X_rest),
    log₂(W/P) ≥ I − A,      Pr[I ≥ A + z] ≤ 2^(−z)   (z ≥ 0).

This is a restriction on any failure, independent of product
assumptions. In particular the previous proof works with d replaced
by the expected sum of positive parts of

    log₂( P₀(X_U | X_rest) / ∏_{i in U} P₀ᵢ(Xᵢ) ).

The expression is evaluated at the realised subset. Its selection
cost is already in A. This can ignore large correlations elsewhere.

## Withhold successful replies too

Suppose two rows always return identical bins. If just one fails,
the other reply gives it away, so the preceding argument saves
nothing. **Temporarily withhold both replies.** Recover the failed
one by flooding, then draw its partner conditional on that answer.
The partner may now cost zero bits. That is fine because the failed
reply has already earned its full saving.

Here is a general form that does not require known groups. For a
fixed positive integer g use b = 65536gc. At each node the witness
may choose two masks

    A₀ ⊆ U ⊆ Z,       |Z| ≤ g |A₀|.

Use Z in place of U in the decoder's bad set. Send A₀ as an extra
mask. First draw all replies outside Z from their joint marginal.
Recover the forecasts using no stamps in Z. Restore only the bins
on A₀ using their forecasts. Finally draw the remaining replies
on Z − A₀ from their true joint conditional law given everything
already restored at this node and the public past. Here the conditional
law refers to the **reply coordinates** alone, ignoring the advice.
At zero-probability conditioning events discard the branch.

The last factors cancel in W/P. The saving at this node is exactly
the conditional surprisal of X on A₀ given X outside Z, for the
true message contribution. Consequently we can charge the positive
part of

    log₂( P₀(X on A₀ | X outside Z) / ∏_{i in A₀} P₀ᵢ(Xᵢ) ).

Minimise over these masks **after** seeing the realisation. This
works because W already mixes over every choice. There is no search
for the masks in the comparison algorithm.

In detail, write h for the total representative count and z for
the total withheld count. Now 96F ≤ 96(z+T), J ≤ 2(z+T), z ≤ gh.
The masks of representatives, withheld rows, exceptions, receivers
and the winner counts have at most 4(z+T) ones or count units.
Their zero charges including patches sum to at most 12pV ≤ 3s.
The same calculation with d the expected sum of the new charges gives

    65536gc E h ≤ d + 5s + 4c E(z+T) + c E J,
    c s Pr[abort] ≤ s + d.

This proves the same cost bound with a constant depending on g.
In particular if the reply law at each node factors across groups
of size at most g, take Z to contain every group hit by U and
select one failed representative per hit group. The numerator
then equals the denominator, even with perfect dependence inside
each group. Group membership can change from node to node.

## A warning about the sufficient condition

Take a direct sum of pairs of rank one. Shuffle the pairs uniformly,
keeping each pair consecutive with a fair internal orientation.
At the first split suppose the sample hits k distinct pairs.
Each untouched pair has a uniform position among the k+1 gaps in
the sampled pair order, even conditional on the sorted sample.
Its two labels have identical slots and identical marginal bins.
If k+1 ≥ 2^b, each bin has mass at most 2^(−b). The two replies
therefore contribute at least b bits of mutual information.
Joint entropy is subadditive across pairs, so these bounds add.
For sufficiently large n, k lies between n/(4L) and n/4 with
probability tending to one by independent pair sampling. Thus the
first batch alone costs Ω(nb) in total correlation.

In this example there are **no closed blocks**, so U is empty and
the refined charge is zero. This separates the two criteria, without
exhibiting a failing input for the one-pass algorithm.

[Lean](../../LinearMatroid/EraseFlood.lean) proves invariance under stamp
replacement, recovery of the missing bin, a scaled multiplication
inequality and the final abort arithmetic. The probabilistic argument
and algorithm composition remain written proofs.


[An exhaustive test](../../scripts/check_erasure.py) takes an alternating eight-cycle
with fixed winners and three fixed anchors. For all 1,088 compatible
orders it recovered every omitted bin (612 erasures, including 113
orders with multiple erasures). For each message and sorted sample it
checked that distinct recovered replies consume at most unit joint
marginal mass in total. With b = 1 the leakage was positive on 363
orders. This tests one split with small parameters.

With adjacent rows paired the same test recovered 567 representatives
and deferred at least one additional reply on 483 orders. For each
message it also checked the total mass after drawing the deferred
replies. Pairing here tests decoding, with no independence assumption.
