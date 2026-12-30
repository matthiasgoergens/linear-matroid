# Guess when the competitors win

[Rebuilding a prefix](PREFIX_REBUILD.md) removes the gap advice and support bound for groups with a bounded number of actual outsider wins.

[Learning only the new directions](GAP_FLAGS.md) uses the rank profile after contracting guessed winners and charges for inversions between gaps.

[Learning gaps in parallel](DATE_REPLAY.md) pays a rank increment per date during training and only the actual losses after replay.

[Two uniform scans](RELEASE_WINDOW.md) can pay almost the whole
sample for a few competing directions. Here is a way around that
example. **Guess the gaps between rows that contain winning
outsiders.** A single gap can account for arbitrarily many losses.
A comparison against its right endpoint lets us learn a basis of
the new directions without identifying any particular winner.

Each candidate can use different gaps. Even within one candidate,
different groups can use different clocks. The groups can compete
for the same rows. We use one public scan per round, and never
sort the outsiders.

## Sample theorem

Use the [release screen](RELEASE_SCREEN.md) notation. Minimise with
strict prices on n labels, ℓ = ceil(log₂(2n)), p = K/ℓ, m = pn.
List reference bases B before drawing the common Bernoulli sample
S, with log list size ≤ Dn/ℓ. Sort S. As usual solve outright if
p ≥ 1 or |S| > 2m. Put R = B ∩ S.

Give exp(O(m)) plans in total, possibly after seeing the sorted
sample. A plan takes T ⊆ R and works in Q = M/(B−T). Partition the
outsiders E−B into groups G. Write U_G for the union of their
fundamental supports on T in Q. Other rows are coloops on T ∪ G.
For each group supply at most k proposed gaps in the sorted U_G,
where k is constant. Name a gap by its next row. No outsider can
win after the last supported row.

Let J_G be the actual outsider winners on T ∪ G in Q. Call a plan
successful if its proposals cover the gaps of all J_G. Let

    V = max(0, max successful plans (|T| − Σ_G |J_G|)).

Set V = 0 on overflow. For any fixed ε > 0, with sufficiently
large constant K, expected O(n) comparisons certify actual winners W
with

    E |W| ≥ E V / p − εn.

The algorithm need not recognise successful plans. It can use
the best certified lower bound from unsuccessful plans as well.

For any supplied partition we can try all proposals when

    Σ_G log₂(1+|U_G|) = O(m).

Indeed k padded choices per group suffice. In particular use
the connected components of Q, where the U_G are disjoint.
One can instead try any short public list of proposal patterns,
even when this sum is large.

## The genuine path

Maintain a separate initially empty H_G in each group. In round j,
take the j-th proposed endpoint x of each group in increasing price
order, skipping exhausted groups. Let P be its supported rows
strictly before x. Scan all labels once in any common order. At
outsider y of this group, do nothing if y is spanned by P ∪ H_G.
Otherwise ask whether y is cheaper than x. If so append y to H_G.

For a successful plan, just after a round,

    cl(P ∪ H_G) = cl(P ∪ {y in G cheaper than x}).

This follows since every charge was cheaper than x and all keys
on the right have been tested or absorbed. The right side is also
the span of P and the actual local outsider winners through this
gap, by greedy on U_G ∪ G. Previous winners were already spanned
over the previous, smaller row prefix. Hence the rank increase
over P and the old H_G is at most the number of new outsider
winners in the gap. Every append raises that rank. In fact there
is equality since the new greedy winners are independent over P
and the preceding winners, which span the old charges over P.

Thus the final charge count is Σ_G |J_G|. Moreover **every actual
local outsider winner is covered at its own price**, by its gap's
charges and strictly cheaper rows. Substituting these spans into
the local greedy certificate shows that every outsider y is
spanned by the union H of the charges and rows cheaper than y.
This substitution needs no independence across groups.

## Simultaneous learning and validation

Use the [branching scan](ORDERED_RELEASE.md#branch-on-comparisons-we-did-not-make)
at every position in the k rounds. Thresholds are all on S.
Keep both replies on a skipped nonblank. Each group has at most
|U_G| appends even on a false path, but these bounds need not sum
to O(m). Instead **retire a state on reaching |T| total appends**
and give it score zero. Keep its weight frozen, counting all later
tests as blanks. A successful positive-score path never retires.

A final ordinary ordered pass starts with the union H as seed.
For each outsider ask if it escapes the span of H and the cheaper
T rows, using the last row of the shortest spanning prefix.
Append on success and apply the same retirement rule. On the
genuine successful path nothing is added. On every nonretired path,
all outsiders except the skips of this last pass are covered,
irrespective of earlier guesses. Delete those skips temporarily.
Greedy rows over H then win in the restricted release by lifting,
and restoring one outsider displaces at most one winner. Score

    |T| − total appends − final-pass skips.

This lower bounds |R ∩ W_B| for the [release nominees](RELEASE_CUBE.md).
Dependence among charges can only help. Earlier skips incur no
restoration cost.

For clarity, with L initial plans use the same normalised mass
cutoff τ = p/2^(b+2) throughout. Over (k+1)n visits total mass is
at most exp(((k+1)m−Σv)/2), where v is the mass of each visit's
successful prefixes. It is at least 2^(−2m) since every path pays
at most 2m halvings. A path with s skips alone has weight at least
2^(bs−2m)/L. Thus Σv = O(m), and s ≤ ηm for arbitrarily small
constant η by taking b large. There are at most (k+1)n + Σv/τ
probes. The genuine path of a best successful plan therefore
scores at least V−ηm. Solve only the best scoring reference's
release, then one nomination batch. The simultaneous concentration
and [cash-out](RELEASE_SCREEN.md#cashing-out) give the stated bound.

## A full-instance consequence

Before sampling allow exp(O(n/ℓ)) choices of B and an outsider
partition per choice. With hindsight choose X ⊆ B. In M/(B−X)
suppose the groups together have

* at most Cn/ℓ local outsider wins, counted with their own rows,
* at most k winning gaps per group, and
* total supported row count over groups at most A n.

Then we can compete with the largest such |X| up to εn in
expectation. Use T = S ∩ X. Contraction preserves only a subset
of local outsider winners, by diminishing returns, and supported
row lists simply restrict to T. Gaps can merge but cannot split.
The expected sum of sampled support sizes is at most Am. Discard
partitions exceeding a sufficiently large constant times m by
Markov, losing arbitrarily little expected score since |T| ≤ 2m
off overflow. Now try all proposals. The loss term divided by p
is at most Cn/K. Take K large and use the sample theorem.

For **direct summands** no partition description is needed. Even
if the decomposition exists only after contracting B−X, use the
finest connected components after contracting B−T. Each component
inherits a subsequence of the winning gaps in its parent summand,
and the total loss cannot increase. This covers any bounded number
of losses per summand, and unbounded losses concentrated in boundedly
many gaps. The [binary obstruction](RELEASE_WINDOW.md) has just
one winning gap per summand on the full rows. Thus one learning
round and validation defeat it in any scan order.

One may also discard a total of a few rows to coalesce nearby
gaps before applying this consequence. Contracting those rows
loses at most their count in the benchmark.

## Scope

The unresolved issue is how to handle many separated winning
gaps without scanning the entire ground once per gap. Merely
encoding the gaps is cheap even for a single group with every
gap occupied. It is the repeated search for a new direction
that costs comparisons. The procedure also still needs a useful
reference from a short list.

[Lean](../../LinearMatroid/ReleaseGaps.lean) checks the per-round
rank bill, substitution of old winners and final coverage from
local deadlines. The online composition, probability and comparison
bounds are written proofs. [Finite checks](../../scripts/check_release_gaps.py)
exercise genuine paths including overlapping supports.
