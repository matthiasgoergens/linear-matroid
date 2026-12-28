# Keeping unreliable anchors as boundaries

A short description might tell us the order of almost all the labels,
in packets of arbitrary sizes. The remaining labels may be anywhere.
How do we use the order without first finding the exceptions?

Here is a way to get the [packet price theorem](PACKET_PRICE.md)
with errors. It lets us combine the unequal packet sizes of
[bracketing](BRACKET.md) with the hidden deletions of
[bucket advice](../entropy/BUCKET_ADVICE.md). A useful technical point
is how to insert into a chain where unreliable anchors still serve
as endpoints of many old certificates.

## The guarantee

Fix any matroid M on n labels and λ ≥ 0. For a matroid N define

    c(N) = minimum over randomised predictors of the worst-order
           expectation of (comparisons + λ · wrong membership bits).

A predictor may return any subset. Both parts are added before taking
the worst case. This finite game can be solved by free structural
work, removing redundant queries. For a proposed ordered partition A
of the whole ground set, let C(A) be the sum of c on its packet minors.
Each contracts all preceding packets, irrespective of the actual prices.

Give any subprobability weights w on proposals. One predictor satisfies,
on every order and for every proposal A of positive weight,

    E [comparisons + λ · wrong bits]
        ≤ 2 C(A) + O(n + log₂(1/w(A)) + λh),                   (1)

where h is the minimum number of labels to erase so the surviving
packet indices are nondecreasing in the actual order. The algorithm
does not know the exceptions, their positions or h. In particular
it pays **no h log n term**. For a proposal on a subset, append all
omitted labels as one last packet and erase them. This increases
the price by at most λ per omission by predicting nothing there.

For exact optimisation take λ a sufficiently large constant times
L log₂(2L) with L = (1+log* n) log₂(2+log* n). Run
[one repair](../repair/REPAIR_FRONTIER.md) using the
[general solver](../general/PACKED_FUTURE.md) on minors. Its expected
cost given the prediction is O(n) plus at most λ per wrong bit.
This converts (1) into an exact comparison bound. For example a
menu of exp(O(n)) proposals needs just one having

    h + Σ_B d(N_B) = O(n / (L log₂(2L))),

where d is worst rank-sized nullity in packet minor N_B. Use local
selection as in PACKET_PRICE. The errors can all lie in one packet,
and the local difficulty can be concentrated in another.

## Credible atoms with holes

Use a joint prior on the true order, A, and an erasure set D giving
agreement. Put Z = (A,D), so H(Z) ≤ H(A)+n bits. We first spend
expected O(n+H(A)) comparisons and set aside a **named** set U with

    E |U| ≤ 40000 E |D|.

On R = E − U we produce certified consecutive pieces called atoms.
Conditional on the entire final history, each atom has probability
at least 1/2 of meeting at most one packet on labels outside D.
The actual D remains hidden. Empty intersections count as success.

Run the [packet price construction](PACKET_PRICE.md#keep-the-pieces-credible-until-the-end)
with these changes. A label is either pending, deferred, inserted
as an anchor, or set aside. Anchors can be retired permanently.
Retired anchors remain in the sorted chain and in R. They still
support brackets and cuts. Search only the live anchors at first.

Let b = 1/20000. Before each trial retire live anchors having posterior
probability at least b of belonging to D. Set aside the pending label
x if its corresponding probability is at least b. Fix the live list
for the whole trial. Use the [usual two tests](BRACKET.md#inserting-into-a-chain-without-finishing-every-search)
on this list. A balanced comparison has both probabilities at least
1/4. It is informative when the probability that both endpoints are
outside D and in distinct packets is at least b. In that case it
buys at least b log₂(4/3) bits about Z since Z then fixes the answer.

* If no balanced comparison exists, test a live slot of probability
  at least 1/2 by its bounding anchors. On success run the insertion
  procedure below. It always finishes the attempt, either inserting
  or setting x aside.
* Otherwise ask a balanced comparison. An informative query ends
  the trial. After an uninformative one repeat the choice once,
  deferring x if two uninformative balanced queries bracket it.
  Otherwise retry unless the slot procedure finished the attempt.

A trial finishes the attempt or makes an informative query with
probability at least 1/4. At deferral the probability the endpoints
are not both clean members of the same packet is at most
16·3b + 4·9b < .005. Indeed before the first test each endpoint's
erasure probability is at most b, before the second at most 4b,
and each observed balanced answer inflates a bound by at most four.

Cancel any deferral whose bracket failure probability later exceeds
.1 before cutting. First cancellations cost at most .005/.1 in
probability per deferral. Make the greedy cuts using **all** anchors.
As before each deferred label enters one of at most two open pieces
with one comparison. A supporting bracket with clean endpoints in
the same packet ensures every clean label inside belongs to that
packet, even if the interval contains exceptions. Hence before
assignment each possible piece has failure probability at most .1.

Reopen provisional pieces whenever failure probability exceeds 1/2,
retaining all their anchors and retirement flags. Even if some
pending labels subsequently leave for U, a failure on a subset
requires failure on the original piece. The probability of first
reopening is at most .2 for each possible piece by conditioning
on disjoint reopening histories. Thus an assigned label costs a retry
with probability at most .4. Cut anchors stay singletons. Pieces
of anchors alone can always be output as singletons. The expected
attempt count is at most n/(1−.05−.4), and the comparison bill
apart from insertion is O(n+H(Z)). Retirements during the process
never cause retries. The argument also applies up to finite horizons.
One may use exhaustive sorting off posterior support.

## The extra search among retired anchors

A live slot can contain g retired anchors in certified order. There
are g+1 possible positions for x. Write d for the smaller number of
retired anchors on either side of x, and K = floor(log₂(d+1)).
Searching exponentially from both ends and then by bisection costs
O(1+K). A long search followed by retirement could waste its cost.
The following **single interval test** controls that risk.

At the history of a successful live-slot test, find the least
integer t ≥ 0 such that the nonempty-probability tail K ≥ t satisfies

    Pr[x ∈ D | K ≥ t, history] ≥ b/2.

If no such t exists use an empty tail. The tail is a central interval
of positions. Test it with at most two comparisons, setting x aside
on a hit. Otherwise do the exact search and insert x. Every set-aside
event has conditional erasure probability at least b/2, including
the earlier direct drops. Summing gives the claimed bound on U.

For j < t the mass of erasures in K ≥ j is at most b/2 times its
mass. Subtract the skipped interval, whose erasure density is at
least b/2. Within j ≤ K < t the erasure density is still at most b/2.
This band is measurable after exact insertion. On disjoint histories
of first subsequent retirement the erasure probability is at least b.
Thus

    Pr[j ≤ K < t and eventually retired] ≤ ½ Pr[j ≤ K < t].

Sum over positive j. In expectation permanent insertions pay for
at least half of all K charges, even though the policy can adapt
to the exact position. Testing the central interval *before* paying
for the position is essential to this argument.

To count permanent insertions, fix the completed run. Imagine all
eventually retired anchors present from the outset, and insert only
permanent anchors in chronological order, splitting gaps. If the
two new gaps have l and r retired labels then d ≤ min(l,r).
Indeed every earlier permanent anchor in this piece is live. An
earlier permanent anchor outside it cannot lie between x and any
of its local retired neighbours, by the certified cuts. Future
retired anchors can only increase the counts in this accounting.

With f(g) = floor(log₂(g+1)),

    f(d) + f(l+r) ≤ f(l) + f(r) + 1.

Sum over the gap splits. Final gaps together have potential O(n).
Thus all permanent K charges sum to O(n) on every run. This proves
the expected linear overhead. [RetiredAnchor.lean](../../LinearMatroid/RetiredAnchor.lean)
checks the tail subtraction, summation and split-tree accounting.
The posterior construction is a written argument.

## Charging exceptions once across the whole partition

Use the shortest-path calculation from [packet prices](PACKET_PRICE.md#merge-by-shortest-paths)
on the certified atoms in R, pricing a segment by c on its
interval minor in the **restriction to R**. The price is minor
monotone. Simulate a larger predictor with contracted labels first
and deleted labels last in public orders and retain just the free
bits. Write y for the nonnegative shortest-path differences. The
price of the returned partition equals their sum.

Fix a posterior realisation of A,D and put H = R − D. Call an atom
pure when its intersection with H meets at most one packet. Group
the pure atoms with nonempty H-part by that packet. For each such
packet take the segment from its first such atom through its last.
These segments are disjoint, since packet indices on H never
decrease. Each segment contains exactly a consecutive portion of
the packet's H-labels and possibly some D-labels. Any pure atoms
without H-labels left outside the segments can be priced separately
at λ per label by predicting nothing.

We claim that the sum of segment prices, including these separate
atoms, is at most

    C(A) + λ (|U| + 3 |D|).                                   (2)

Here is a simulation proving the claim. For a segment J assigned
to packet B simulate the predictor on the packet minor of B, giving
it the true local order on J ∩ H. Put the other H-labels of B on
the appropriate earlier or later side, in a fixed order there.
Put all remaining B-labels first by ID. These instructions need
only the proposal, the sets, and the division into segments. They
require no comparisons to labels outside J. Retain the bits for
J ∩ H and predict zero for J − H.

The only issue is the difference between the two **target** greedy
answers on J ∩ H. Maximise this difference over local orders in
each J independently. All the maximisers can be realised together.
Concatenate them on R in segment order, filling intervening atoms
arbitrarily. This fixes an order on H. On E concatenate the proposed
packets with the simulated orders, choosing the public orders of
the flanking H-labels to agree with this filling. Equivalently,
choose the filling in the gaps first and use its induced order for
all flanks. This is possible because one segment per packet was
used and H is monotone in packet index. The two global orders agree
on H. The flanking orders never affect the target bits on J ∩ H
since all their predecessors outside J are fixed as sets.

Deleting down to H from either global order preserves all winners
on H, admitting at most one new winner per deletion. Thus the sum
of the maximum target discrepancies is at most

    |E − H| + |R − H| ≤ |U| + 2 |D|.

This counts each missing label globally, however many segment
boundaries it crossed. The bits predicted zero outside H, including
the separate atoms, cost at most another λ |D|. The expected
comparison and prediction bill of each simulated algorithm against
its own target is at most its packet price on every local order.
This proves (2) for the sum of the individual worst-case prices.
The simulation only bounds prices. The algorithm never receives
H or the association of segments to packets.

Sum the y's over pure atoms. This is bounded by (2), since each
segment's y-sum is at most its price. Conditional expectation
covers each y with probability at least 1/2. Therefore the expected
price of the computed segmentation is at most twice the expected
right side of (2). Run its local predictors and predict zero on U.
The restriction to R differs from the original target on at most
|U| retained bits, and there are at most |U| omitted bits. Including
the cost of finding the atoms gives

    E [comparisons + λ · wrong bits]
        ≤ 2 E C(A) + O(n + H(A) + λ E |D|).

As usual, for any prior on orders choose the best proposal on each
order for the claimed bill and a minimum erasure set. Apply the
coding inequality and finite minimax to the excess over that bill.
This proves (1). If all weights vanish there is no guarantee to meet.

## Consequence for the general problem

For any fixed 0 < ε ≤ 1/2 replace the factor 2 on C(A) by
1/(1−ε), with constants depending on ε in the O term. Multiply
b and the .1 stale threshold by ε, and reopen at probability ε.
The cancellation and retry bounds still hold, while the final
coverage is at least 1−ε.

Consider minimax priors at records R for exact expected comparison
cost per label, assuming these records diverge. Even after any
preparation T costing o(nR), let a hidden ordered partition A have
conditional entropy o(nR) and expected o(n) erasures. Write F(N)
for the optimal exact worst-order expected comparison cost. Then

    E Σ_{B in A} [R |B| − F(N_B)] = o(nR).

Indeed choose λ/R tending to infinity slowly enough that
λ E |D| = o(nR). Apply the prior guarantee conditional on T
with fixed ε. Every prediction price is at most the exact price,
and those sum to at most nR by the record definition. Thus the
expected number of wrong bits is O(nR/λ) = o(n).
The [repair bound at the record ceiling](../repair/SAMPLE_POTENTIAL.md)
then finishes at o(nR) additional cost. For error fraction z its
extra cost divided by nR is O(z(1+log₂(1/z))) plus O(1/R), tending
to zero in expectation. The minimax prior forces total cost at
least nR, giving a lower limit of at least 1−ε for the expected
sum of exact prices divided by nR. Let ε tend to zero.

This strengthens the [exact partition condition](PACKET_PRICE.md#what-a-counterexample-must-preserve).
Even moving a vanishing fraction of labels arbitrarily before
choosing the local algorithms cannot make a positive fraction of
the mass substantially easier on such priors. We have no proof
that sufficiently cheap approximate partitions always exist.
