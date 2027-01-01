# Replaying imperfect packets across arbitrary comparisons

[Downset replay](DOWNSET_REPLAY.md) removes the reverse cutoff family by recursing on fewer keys while keeping the original matroid and order promise.

[Shared donors](BLOCK_REPLAY.md) give exact optimisation with different overlapping cutoff families for winners and losers under arbitrary prior comparisons.

Take an arbitrary matroid on n labels, a known partial comparison
order R, and a partition into p packets. Greedy scans cheapest first
with strict prices. For each extension of R measure the least number
of winner bits that must change for the winners to be a prefix in
each packet, in that extension's order. Let e be the maximum of this
error over extensions. Both the prefixes and the exceptions can vary.

Put H = 1 + log* n and a = ceil(log₂(2H)). **Exact optimisation on
each input takes expected additional comparisons**

    O(n + (p + e) H a⁴).

There is no colouring or locality assumption on R. We need the
partition once, with no promise on minors. Only comparisons count.
The cost of obtaining R is extra. In particular linear preparation
with expected p + e of order at most n/(H a⁴) would
suffice for the general conjecture. We do not know such a preparation.

[Earlier replay](PACKET_REPLAY.md) pays one less a on p and e but multiplies
the error term by a colouring number. Its marks are reliable on every
future proxy order. Here we control them only on the **actual input**.
The main danger is that a retired loser can win on a later proxy,
consuming a place we wanted to use for a fresh decision. We bound
such promotions by a constant times the actual errors to date plus
an additive term. This multiplier applies only to the number of
labels still unresolved. Errors in the marks themselves add.

## Organisation

Split packets arbitrarily to size at most D = ceil(H a⁴). This gives
q ≤ p + n/D packets and preserves the error bound by restriction.
Use T = 1 + ceil(log₂(H a²)) rounds. Keep the entire matroid.
Each packet has a retired yes prefix, an active interval and a
retired no suffix in true order. These are predictions.

In a forward pass use the partition below, still working in actual
cheap-first order inside each packet.

* Divide the s active labels into consecutive pieces of size
  ceil(s/16), with a possibly shorter last piece. Skip empty regions.
* Divide the retired no suffix into consecutive pieces, the first
  of size one and each next size at most four times its predecessor.
  Keep O(log(2D)) pieces per packet as explained below.
* Retired yes labels need no pieces.

Use the analogous partition in the dual on reversed prices, with
the roles of yes and no exchanged. Run both passes before making
new marks. Throughout, condition on the fixed true order and all
history before the pass. All new sampling is fresh.

## Clocks on pieces

Use positive even true positions w. For each active interval and
separately each no suffix give every piece after the first a fixed
release just after the preceding piece maximum (add one). Other
releases start at zero. For a sample S each label also gets the
latest sampled price through it in its own piece. Outside pieces
use its own price if sampled and zero otherwise. Take the larger
release, then propagate by taking the maximum over each closed
R-downset. Call the result t_S. Break ties by a fixed extension
of R. All the resulting orders extend R, t_S ≤ w, and the full
sample gives w. Earlier pieces within the same region strictly
precede later ones. The proxy need not respect incidental comparisons
beyond R.

Here is the sampling experiment. The algorithm computes only the
last clock and its greedy basis. Let J = max(10,ceil(log₂ D)).
Start with all labels. For j = J,J−1,…,10 do two successive
thinnings at that j. In each piece of size m bisect its true order
to depth j, retaining singletons. In each resulting cell take a
fair independent half of the current sample conditioned on keeping
at least one. This is possible because the preceding cells refine
these. Use independent coins across cells. Outside pieces halve
without conditioning. Finally thin once more, independently at
rate 1/T with **no** conditioning.

### The cost of forcing one key

At any one thinning fix the fine sample and its clock f. Let t be
the new clock. Consider predetermined pairs (x,y) within packets,
with each role used at most c times. Count as bad those with

    f(x) < t(y),   x loses at f,   y wins at t.

The conditional expected count is at most 2ce for a conditioned
step and Tce for the final step.

Indeed restore the supplier of f(x) if it is a sampled price.
It is fixed before the thinning. A fixed release needs no restoration.
The new clock s has t ≤ s ≤ f, s(x) = f(x) and
s(z) ≤ max(t(z),f(x)) everywhere. Thus s(y) = t(y) for a bad pair.
By [one-key restoration](PACKET_FLIP.md) x still loses and y still
wins. This forces a prefix error in that extension of R. All such
pairs witnessed in the same outcome cost at most ce since a label
cannot be both winner and loser there.

For each pair, conditional on the other coins, the supplier coin
has probability at least 1/2 of being present at a conditioned
step (possibly it is forced), or 1/T at the final step. Forcing it
therefore costs at most the stated probability ratio. Sum over pairs.
This argument uses upward closure of the nonempty-cell requirement.
Sampling exactly one member per cell would invalidate it.

## Two estimates for one pass

Write u for the total active size. Let gᵢ be the true winner count
in active interval i, cᵢ the final proxy count there, and sᵢ its
size. Let l be the number of true winners in retired no suffixes.
We claim

    E Σᵢ (cᵢ − gᵢ − ceil(sᵢ/8))₊ = O(a e),                  (1)
    E [proxy winners in no suffixes] = O(l + q + a e).         (2)

**Active intervals.** At a conditioned step put d = 2^j.
If m ≤ d the entire piece stays at true prices and a new winner
there was already a winner, since other clocks only decrease.
Otherwise pair each y after the first b = 2 ceil(m/d) positions
with x exactly b places earlier. The interval (x,y] contains a
whole cell, hence a retained sample, so f(x) ≤ w(x) < t(y).
Consequently the coarse count is at most the fine count plus
b ≤ 4m/d and the number of bad pairs. The shifts over both
thinnings at all j sum to at most m/64 per piece.

In the final step match each position of each noninitial piece to
the same position of the preceding piece. Fixed releases give the
strict separation again. The only unmatched cost per active interval
is ceil(sᵢ/16). For rounding, the total integer unmatched cost is
at most floor(sᵢ/64) + ceil(sᵢ/16) ≤ ceil(sᵢ/8). Summing the
bad-pair charges proves (1).

**No suffixes.** Use the same within-piece shifts until the final
step. We cannot afford a fixed fraction of the retired population.
In the coarse order of each step discard at most e exceptional
labels globally to leave prefix answers. Charge exceptional winners
directly. In any suffix let the last piece containing a remaining
winner have size m and all preceding pieces total z. All those
z positions win except for discarded labels. Since m ≤ 4z+1,
the total size through that piece is at most five times the number
of coarse wins plus five times the local exceptions plus one.
If no such winner exists no shift cost is needed.

Writing C for the coarse suffix count summed over packets, F for
the fine count and B for the bad pairs, we have pathwise

    C ≤ F + e + B + (4/d)(5(C+e)+q).

The sum of 20/d over all conditioned steps is below 1/4. Sum to
the step of maximum count, bound all right-hand counts by that
maximum and absorb. Its expectation is O(l + q + a e).
In the final thinning each noninitial piece maps into its predecessor
with congestion at most four by the size rule. Charge at most q
initial singletons and at most four times the preceding total wins,
plus the final bad pairs. This proves (2). We never condition on
the identity of the last occupied piece when charging bad pairs.

## Making actual decisions

Propose the cheapest (cᵢ − ceil(sᵢ/8))₊ active labels as yes.
By (1) and the actual prefix error at most e, the expected number
of incorrect proposals is O(a e). In detail replacing gᵢ winners
by the first gᵢ positions creates at most as many false positives as exceptions
to an optimal prefix on the interval. The dual proposes no from
the other end with the same bound. Resolve overlaps in favour of
yes. Their size is bounded by the number of incorrect proposals.

Let Eᵢ be the expected number of wrong marks after i rounds and
Uᵢ the expected active population. Then Eᵢ = O(i a e).
In the forward pass retired yes labels use at most their own size
in wins, and (2) pays for retired no labels. Use the reverse estimate
in the dual. The two ranks sum to n. Subtract the two allowances
u/8 + q and the overlaps to obtain

    Uᵢ₊₁ ≤ Uᵢ/4 + O(q + Eᵢ + a e).

Thus U_T = O(n/2^T + q + a²e) and Σ_{i<T} Uᵢ =
O(n + a q + a³e). Assign remaining labels arbitrarily and apply
[sparse repair](../repair/ROOT_REPAIR.md) on the original matroid.
The expected cost is O(n + H a²(q + a²e)), since T was chosen
to absorb n/2^T.

## Implementation in the comparison model

**Maintain the pieces.** Use linear selection for the constant
number of active cuts, including new retirement boundaries. In
each pass the newly retired batch lies just before the old suffix
in that orientation. Divide the new batch into pieces of sizes
1,2,4,…, truncating the last, by cutting from the large end.
This costs linear comparisons in the batch size by geometric
summation. Save piece maxima. Concatenate with the old list,
keeping the first singleton. Whenever consecutive sizes x,y,z
satisfy y+z ≤ 4x, merge the latter two without comparisons.
The fourfold bound persists and after merging one of every
next two sizes exceeds twice the current size. Hence the list
length is O(log(2D)). The same maintenance in reverse handles
new yes marks. Total new-batch work is O(n).

**Sample ranks before labels.** The whole thinning experiment
within a piece depends only on positions. Generate it on those
positions for free, then use selection only for the final surviving
positions to find their labels and the gaps between them. With k
survivors this takes O(mk) comparisons, including zero if k = 0.
This gives all releases without knowing the full order.

With d = 2^j there are at most d cells in a piece. Given h ≥ 1
members in a cell, its expected count after one conditioned half
is h/(2(1−2^(−h))) ≤ h/2+1. Starting with expected count at most
8d, two steps therefore leave at most 4d, sufficient for the next
level. This starts at J and ends at d = 1024. Thus each piece
has O(1/T) expected final survivors. The expected selection cost
summed over T rounds is O(n). Outside the pieces the expected
sample size is O(n/D) per pass by ordinary thinning, and membership
is sampled directly on labels.

**Optimise on the clocks.** Including fixed releases there are
O(q a) expected distinct keys per pass. Each nonbottom key is a
label price or that price plus one, so their comparisons use at
most one actual comparison. With m such keys including bottom,
find the n downset maxima and compute the proxy basis by grouped
increments exactly as in [replay](PACKET_REPLAY.md#paying-for-repeated-decisions).
The expected cost conditional on the releases is

    O(m H log₂(2H+n/m) log₂(2+n/m)) = O(m H a² + n/a).

For n/m ≤ (2H)^4 both logarithms are O(a), and for larger ratios
the linear term on the right covers both. Sum over O(a) passes
and substitute q ≤ p + n/D. Including active work and final repair
gives the claimed bound.

## Verification scope

[StrataReplay.lean](../../LinearMatroid/StrataReplay.lean) checks
the conditional coin inequality, sample-size recurrence, occupied
length and absorption arithmetic. [PacketFlip.lean](../../LinearMatroid/PacketFlip.lean)
checks the restoration implication. The complete algorithm and
probability analysis are written arguments.

[Checks](../../scripts/check_strata_replay.py) exercise 10,000
successive merges and enumerate 13,902 small coin outcomes with
conditioned and biased sampling on binary matroids. These check
local claims, including cases where restoration changes the target.
They do not implement the fast grouped solver.
