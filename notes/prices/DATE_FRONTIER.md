# Encode dates by inserting into a live list

Two distant residuals can still tell us about each other. If the
decoder can deduce the relative order of their dates, it can use that
order even without recovering either block. A histogram costs little
because there are few triggers. Repeated dates can be arbitrarily
frequent.

## A coding lemma for weakly ordered data

Let a known finite poset carry unknown nondecreasing integer dates.
Suppose the decoder knows the histogram of dates. Assume that every
antichain meets at most w **distinct dates**, with no restriction
on the number of elements sharing one date. For N elements the
assignment costs at most

    N ⌈log₂(2w+1)⌉ bits.

Keep the minimal remaining elements in groups of equal date, ordered
by increasing date. Insert newly minimal elements in public label order.
With j live groups there are j choices to join a group and j+1 gaps
to open a new one. Encode the choice. At every insertion the live
elements form an antichain. Once all minima are present, remove one
label from the first group, breaking ties publicly. Give it the
smallest unused date in the histogram. Discard empty groups.

This is correct by induction. Each remaining element is above a
minimal one, so the first group really has the next date. Insertion
needs only the relative order of the groups. Each label is inserted
once. A known preorder works too, by collapsing mutual reachability
or breaking ties in each equivalence class consistently. The bound
depends on the actual dates, so an encoder can use a reserved failure
branch for inputs outside the promise.

## A packing obstruction for arbitrary matroids

Use [sequential bins](NESTED_REPORTS.md) twice at each node with
the same sample and hidden plan. Each pass conditions on all earlier
public replies. Intersect the second bin with the first. A residual
now means an ordinary nonanchor closed outsider whose final interval
straddles its own date. The retrospective decoder works as before.
Write D for the expected count of these residuals across the
prediction traversal. Let

    d = 2^16,    K = 2^(dc),    c = ⌈log₂(16(1+log* n))⌉.

For each residual choose a shortest path inside its block towards
the trigger. Keep the first d edges, or stop at the trigger if
sooner. Choices can depend on the whole input. Call the retained
path the arm. A pack consists of K residuals in a single node with
the following properties.

* Every arm has d edges and stops before its trigger.
* Their dates are distinct. The first-pass bins of their roots all
  straddle **one common integer**, which need not be their date.
* The arms are vertex disjoint with no fundamental exchange edge
  between any two.
* Each pair can occur in either strict date order on alternative
  inputs agreeing on the first-pass history, true local basis,
  trigger header, and the fact that both arms are internal to their
  respective closed blocks. Require also that the roots are ordinary
  closed outsiders and their first bins straddle their own dates
  on the alternatives. Different pairs may use different inputs.

Use any maximal packing without reusing a residual as a root. Arms of
**different** packs may intersect. Let P count unpacked residuals in
expectation. On failure of the same expected repair budget as in
[rollback](ROLLBACK.md), we must have

    D > 2^14 n,      2^24 P < D.

Thus almost all residuals must pack, even for the worst choice of
shortest paths and maximal packing. This is a statement about
expectations, not conditioning on a bad run.

## How the decoder obtains a poset

Send the unpacked root mask and the degrees of the union E of
their arms. Run the [possible-edge construction](CROSSING_REPORT.md).
The resulting U contains every selected arm. Its edges are internal
by the degree identity. Each connected component of U is therefore
inside one true block.

The decoder can now enumerate all orders consistent with the pilot
history, local basis, trigger header, marked roots being ordinary
closed outsiders whose pilot bins straddle their dates, and every
edge of U being internal. Restrict each marked component to be
inside a closed block. The true order witnesses nonemptiness. This
uses no second-pass information apart from the transmitted advice.
The enumeration need not impose that the encoder would choose this
particular message.

Use every weak date inequality true on **all** these orders. This
is a preorder on the marked roots. In particular an exchange from
a winner in one marked component to an outsider in another implies
the first date is at most the second. This also gives free propagation
along arbitrarily long directed paths. A component containing its
trigger has known date. Set aside all roots with uniquely determined
dates before forming the list.

Break equivalences in the preorder by public ID. Consider any
antichain in the resulting poset and select one root per distinct
actual date. Each selected root has a full arm avoiding its trigger.
The pilot date ranges (l,h] must overlap pairwise since disjointness
would force an inequality. They have a common integer by taking the
largest left endpoint plus one. An intersection or exchange between
two arms would force an inequality too. Incomparability supplies
orders witnessing both strict directions, even with more constraints
than required in the pack definition.

Consequently K distinct dates would give a new pack of unpacked
roots. This contradicts maximality. Send the histogram of the
remaining marked roots and apply the lemma with w = K−1. A word of
dc+1 bits suffices per insertion. Fixed dates cost no insertion.
As a result the decoder knows all marked dates before the second
pass starts. It never has to know the individual paths.

## Paying for the information

A node of size m has at most m/⌈log₂ m⌉³ triggers. Send one count
of at most m per distinct header date, including zero counts as
necessary. This adds O(m/⌈log₂ m⌉²) bits. Enlarge the absolute cutoff
to keep the expected total header and exception allowance at n.

Generate the pilot under the public law. For each marked second-pass
row force the bin cut by the reconstructed date. It exists on the
true branch because the final interval straddles that date, and is
unique. It has conditional probability at most 2^(−(2^20)c)
because it contains at least two slots. The second row order can
be adaptive. A hypothetical decoder with an impossible message
discards its branch.

With p = 2^(−c) use an independent mask at rate p and degree mass
(1−p)p^j for integer j. The sum of degrees is twice the number of
distinct arm edges. Including patches the defaults cost at most
6pV, with V ≤ 4n(1+log* n). The mask and insertion charges together
are at most (d+2)c per marked root. Thus the two likelihood accounts
of [sequential bins](NESTED_REPORTS.md#accounting-and-one-application)
give, using expectations throughout and allowing slack,

    2^20 P ≤ 8n + J + (d+6)P + 2 E,     E ≤ dP,
    2^32 R ≤ 8n + J + 2D,    J ≤ 2(R+T),    2^24 T ≤ n.

Here E in the display counts edges, J changed basis bits, R unresolved
final forecasts and T exceptions and skips. The second account still
uses the full residual mask, independently of the list code. The
claimed inequalities follow if 2^16(R+T) > n.

In each pack trim both outsider endpoints of each arm. By the
[induced-path argument](WITNESS_CLOCK.md#4-why-excluding-a-fan-suffices)
the projection onto the remaining labels is the direct sum of K
copies of the cycle matroid of the (d/2)-spoke fan. This minor
alone says less than the packing statement. For example, one long
fan can already contain many disjoint shorter fans. The date,
history and common-cut requirements are important.

The public cost stays O(n H log₂(2H)), H = 1 + log* n, for the
prediction. The [repair argument](../general/POSTERIOR_FLOOD.md#4-why-a-single-traversal-suffices-on-a-record)
suffices if the packing obstruction is excluded on the relevant
record priors. Whether it is always excluded remains open.

## Checks

[Lean](../../LinearMatroid/DateFrontier.lean) checks the insertion alphabet,
decoding comparisons to old groups, the minimum-date implication,
common cut, separation and final accounting. The finite poset
iteration, alternative-order construction and likelihood argument
are written proofs. [Tests](../../scripts/check_date_frontier.py) replay the list
code without giving dates to the decoder, reconstruct possible edges
by stub matching and exercise small packs on synthetic graphs. They
use only graph and interval implications, so they test the weaker
packing variant without the alternative-order condition. They do
not simulate posterior probabilities or the asymptotic parameters.

[Counting changes of direction](../general/TURN_REPLAY.md) allows a single arm step to follow a directed path through many bases.
