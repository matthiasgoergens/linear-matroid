# Count the winners an outsider will bring in

[Posterior probes](POSTERIOR_FLOOD.md) let the comparison budget
change after every search. A remaining obstruction requires both
counters to be unexpectedly large on the same admissions.

The [interval decoder](AMBIGUOUS_FLOOD.md) counted how many times
an outsider was passed over before it entered a block. Here is a
second counter with a **linear total value**, even if every outsider
touches every earlier block. It gives a more general sufficient
condition for the faster bound. An example shows the limit of this
saving for exact decoding.

## Count down on unseen neighbours

Fix the local optimal basis and closing plan as in [FLOOD](FLOOD.md).
Use public deterministic tie breaking in the walk. Whenever we
enter an outsider, immediately mark all its remaining adjacent
winners seen, before considering the next outsider. This includes
the trigger at the start of a block. Earlier blocks stay seen
forever. The walk with true membership answers is independent of
the slot intervals used to implement the tests.

At an ambiguous encounter with y count its adjacent winners that
are still unseen, obtaining k. For fixed y these counts decrease
strictly from encounter to encounter. We ask at most once per
block, and a later encounter requires a winner in that later block
that was still unseen at the earlier encounter.

On the first ambiguous question about y, read zero if there will
never be an ambiguous yes. Otherwise read 1 plus the unseen count
at that yes. Admit y exactly when 1+k equals this token. Strict
decrease proves correctness. As before the encoder can simulate
the walk with true answers, and decoding reproduces that walk by
induction. A later unambiguous admission needs no yes token.

Let k_y be the unseen count at admission in the true walk, zero
for terminals and triggers. **All k_y are fixed across passes.**
An outsider takes its k_y winners immediately. No other outsider
can take them again. Consequently

    Σ_y k_y ≤ rank,      #{y : k_y ≥ d} ≤ rank/d   (d ≥ 1).

The encoder can choose the shorter of the forward and reverse
codes with a direction bit. For an admission after j ambiguous
questions the two positive tokens are j and 1+k_y. Including
the direction bit and using gamma codes, the length is at most

    2 + 2 log₂(2 + k_y).

For u outsiders needing tokens this costs at most
2u + 2u log₂(2 + rank/u) by concavity. There is no separate
charge for naming those u outsiders. A more useful consequence
is that we can assign different probe budgets to different labels.

## Where to spend comparisons

Use H,c,q from [interval decoding](AMBIGUOUS_FLOOD.md), including
q = ⌊√c⌋ ≥ 2. At each m-label node **before the first pass** assign
public integer weights w_y ≥ q to all labels, of sum at most 2qm.
These can use the sorted sample, past comparisons and unweighted
matroid. Keep them fixed across passes at this node.

**Sufficient condition.** Whenever a token is read for y its code
length is at most 4w_y. It suffices, for example, that k_y ≤ 2^w_y
for every closed nontrigger outsider. The original forward bound
also suffices using uniform weights q. No restriction is imposed
on terminal outsiders. As before we can allow excess bits X, the
maximum over passes of the total excess above 4w_y across the
prediction traversal, with conditional expectation at most cn
per n-label prediction.

Then exact optimisation has expected comparison cost

    O(n H c² / log₂ c).

The hypothesis concerns all attempted predictions, including repair
calls. There is no need to verify it. The cutoff and fallback from
interval decoding retain the general O(n H c²) guarantee.

**Proof.** Run the populations as before but give each forecast
of y reward exponent b_y = 65536 q w_y and b_y+c probes.
There are at most two per label so this costs O(cm) per node
per pass. The [weighted row calculation](../prices/SHARED_PRICES.md) is
per forecast, with growth at most 1+2^(−c) independently of b_y.
Let Sᵢ be the sum of w_y over unresolved labels, counting once
per node, in pass i. Initially S₀ ≤ 2qV where V ≤ 4Hn is total
nonleaf volume. A token can only be needed on a label unresolved
in the preceding pass. With the same Z,J,T as in interval decoding,

    65536 q Sᵢ ≤ 3n + Z + cJ + X + 4 Sᵢ₋₁.

Put Rᵢ = Sᵢ/q, which dominates the number of unresolved labels.
With A = (3n + Z + cJ + X)/(32768 q²) this implies

    2q Rᵢ ≤ q A + Rᵢ₋₁,    R_K ≤ A + 8Hn/q^K.

Take K = ⌈log_q(8192H)⌉. Since c ≤ 4q², E Z ≤ n, E X ≤ cn
and J ≤ 2(R_K + T), we obtain

    E R_K ≤ (2n + 2 E R_K + 2 E T)/8192 + n/1024.

Together with E T ≤ n/1024 this gives expected misses below n/96.
The rest is [prediction repair](../repair/PREDICT.md).

A hypothetical choice w_y = q + ⌈log₂(1+k_y)⌉ always fits the
budget because ⌈log₂(1+k)⌉ ≤ k for integers k ≥ 0. **That choice
is hidden.** One valid public test is to maximise k_y separately
for each y over compatible orders at node entry, then check the
sum of these logarithms. Free enumeration permits this. The sum
of coordinatewise maxima need not obey the sum bound for one
order. Finding a good public allocation in general is open.

## Many independent long counters

Here is a binary example where the concavity bound is sharp up
to constants. Choose h ≥ 2, cap a ≥ h+1 and r ≥ a. Take h triggers
t_i, each with a private winners. Add r outsiders y_s and rh winners
x_{s,i}. Each x_{s,i} is adjacent just to y_s and t_i. Give the
private winners only their trigger as neighbour. Use identity
columns for the winners and the indicated binary columns for
outsiders.

All winners come first. Take the triggers in index order as the
anchor chain. Independently choose j_s in {1,…,h} and place y_s
immediately before t_{j_s}, breaking ties by s. Prior to that
trigger each newly inserted y_s joins its remaining x vertices,
forming a separate component of size at most h+1. Each trigger
closes even with just its private winners. Thus y_s enters block
j_s and brings h−j_s new winners there. With full intervals on
the y_s and exact slots elsewhere, the two tokens for y_s are
j_s and h−j_s+1.

The same public intervals, basis and header allow h^r distinct
block assignments, with no geometric exceptions. Any binary
prefix description of the exact assignments needs at least
r log₂ h bits on average under independent uniform choices. Here
m = Θ(rh) and u = r. This rules out a universal O(u) message
for exact decoding from these data. The example also illustrates
how to pay for the hard labels if their identities are public:
give the y_s weight q+⌈log₂ h⌉ and all others q. The extra sum
is at most rh. This calculation concerns this family of orders
at one node, not arbitrary orders of the binary matroid. The
lower bound is for the prescribed anchor data, not for finding
an optimal basis.

## Why taking separate worst cases can fail even on graphs

At the first node take the cycle matroid of the complete graph on
v vertices. Write m = v(v−1)/2, L = ⌈log₂ m⌉, a = L³ and
h = ⌊a/2⌋. Prescribe the sample to be a matching of h edges and
fix its sorted order t₁,…,tₕ. These are the only public comparisons
so far. Choose **any** edge y avoiding the matching vertices.

Make a spanning tree with a path of h edges x₁,…,xₕ between the
endpoints of y. Use vertices outside the matching. For each i
attach two private paths to the two ends of xᵢ, one of length
one and one of length a−1, ending at the two endpoints of tᵢ.
All interiors are fresh. There is room for h+1+ha vertices for
large v. Hang any spare vertices as leaves. The fundamental path
of tᵢ now consists of its private edges and xᵢ alone, and the
fundamental path of y consists of the x's.

Put the tree edges first, then the one-copy construction above
with j = ⌈h/2⌉, then all unused edges. The unused edges cannot
change an already closed block. The tree is the greedy basis.
At pass zero y has full interval and both its forward and reverse
tokens have size Θ(h). This works for each of (1−o(1))m different
choices of y with the **same public sorted sample**. Consequently
a public allocation required to dominate every possible first-pass
token length pointwise needs Ω(m log h) total weight, exceeding
2qm since log h grows faster than √(log(1+log* m)).

This does not refute the aggregate condition. The sample is
prescribed and can be very rare. Also the example has sublinear
rank, so the disjoint sum bound itself makes the long counters
cheap in aggregate. The obstruction specifically rules out
summing independent worst cases as a universal proof.

[Lean](../../LinearMatroid/UnseenFlood.lean) checks strict decrease,
uniqueness of the token test and the disjoint sum bound. The
weighted iteration uses [the existing recurrence](../../LinearMatroid/AmbiguousFlood.lean)
after clearing denominators. The comparison and probability
argument is written. [Tests](../../scripts/check_ambiguous_flood.py) exercise
both decoders on generated graphs and enumerate all 256 joint
positions at h = r = 4 (the construction itself works for
r < a too).
