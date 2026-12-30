# Record highs are exactly distinct nominations

[Common bases for several hidden orders](../prediction/FACE_SURVIVAL.md) give a decision test via the survival probability of an adaptive sequence of price splits.

A reference basis B can look unpromising because a few early winners
keep winning every projection. How many different winners could one
expose by getting past those blockers? Here is an exact answer using
the [rank profile](../exchanges/RANK_PROFILE.md). The record test and
all the orderings in it are for analysis. The comparison algorithm
only needs B.

Minimise in strict order. Let G be the winners in cheap-first order
g₁,…,gᵣ. For J ⊆ B write F(J) for greedy after contracting B − J,
excluding contractions. Each row b outside J nominates the unique
new winner in F(J+b) − F(J). Write v(J) for the number of distinct
nominees, excluding F(J) itself.

Order the rows of B arbitrarily as b₁,…,bᵣ. Write Pᵢ for the first
i winners and Dⱼ for the first j rows. Take separate parallel copies
in the two lists, including for common elements. Define

    aᵢ = first j such that gᵢ is spanned by Pᵢ₋₁ ∪ Dⱼ.

These indices are a permutation. At fixed j, exactly j winners
fail their greedy test after contracting Dⱼ since G spans and Dⱼ
is independent. Failures persist as j increases. Equivalently aᵢ
is the position of the row that knocks out gᵢ. In the transpose,
bⱼ raises rank over Dⱼ₋₁ ∪ Pᵢ precisely when its partner g is after
position i. Indeed the rectangle rank is

    r(Pᵢ ∪ Dⱼ) = i + j − #{s ≤ i : aₛ ≤ j}.

## The identity

For every integer d ≥ 0,

    max_{|J| ≤ d} v(J)
      = max over row orders and ≤ d skipped entries of a
          of the number of strict record highs in the remaining list.

Skip entries **after** computing the permutation. A record is larger
than every earlier unskipped entry, including the first by convention.
The maximum allows hindsight on both sides.

### From records to nominations

Scan G in order, interleaving the rows of B in their chosen order.
Immediately before gᵢ bring the row prefix up to the largest
unskipped aₛ through i, using zero if none. Append any remaining
rows at the end. Run greedy on this mixed list, and let J be the
rows it rejects.

Only skipped winners can be accepted, by the definition of aᵢ.
The number accepted is exactly |J| by total rank. Moreover they
are precisely F(J). To see this, move the accepted rows B − J to
the front. Every previously accepted winner stays independent over
the earlier accepted labels and these rows by independence of the
entire accepted basis. Every rejection is still spanned. We may
ignore global losers throughout since earlier winners span them.

At a record gᵢ with j = aᵢ the row bⱼ is inserted immediately
before gᵢ and is accepted by the transposed test. Without bⱼ,
gᵢ would raise rank over Pᵢ₋₁ ∪ Dⱼ₋₁. It still does so after
adding all later accepted rows. Each such row raises rank even
over the preceding rows and gᵢ and the preceding winners, hence
also over the smaller set encountered in this argument. Adding
one such row preserves the unit gain of gᵢ. Dropping earlier
rejected rows cannot hurt. Thus gᵢ wins in F(J+bⱼ), and it was
absent from F(J). Every record gives a different nominee.

### From nominations to records

Put C = B − J. Order C by increasing price of its nominees,
breaking ties arbitrarily, then append J. Skip the winners F(J).
For a distinct nominee x let T consist of rows of C whose nominee
is x or dearer. Let P be the winners strictly cheaper than x.

For every b in T, removing b from the contractions C adds no win
in P. By the rank formula for initial greedy counts this says

    r(P ∪ C) = r(P ∪ (C − b)) + 1.

All these rows are therefore coloops in the restriction to P ∪ C.
Removing them together lowers rank by exactly |T|. Hence contracting
C − T instead of C adds no win in P either. Every unskipped earlier
winner has thus already been knocked out at row prefix C − T.
But x still wins there, since it wins on removing just one row
nominating it. Its index is a record.

The budget really is **at most** d. Over the binary field take
unit rows 1,2,4 in bit notation and outsiders 6,3,7. Price the
outsiders first in that order, then 4,2,1. Two distinct singleton
votes occur, but every release of exactly one row leaves only one
distinct new nominee. Ordering the rows 4,2,1 gives the profile
2,3,1, with two records even after skipping the final entry.

## Comparison payoff

Release a Bernoulli p sample S of rows, solve F(S), and report it
and every one-row extension. Write W for this union. Simultaneously
as a bound on its expectation, for every hidden row order and skip
set of size at most d with m records,

    E |W| ≥ m − d/p.

Indeed select one different nominating row per record from the
forward construction. Whenever sampled, it brings its nominee into
F(S ∪ J). At most |J| of these sampled nominees are absent from
F(S), by unit growth. For each nominated row b the probability
that it was sampled and its nominee wins on S equals p times the
probability of winning on S+b. Sum and use distinctness. This is
the same coin argument as in [sampling target names](TARGET_SPONSOR.md),
now with an exact extremal interpretation.

At p = 1/ceil(log₂(2n)) this costs expected linear comparisons by
[adaptive minima](RELEASE_SCREEN.md#cashing-out), followed by one
batch of set minima. For a recursive sufficient condition on every
two-base input of rank r, it suffices to prepare B in expected O(r)
comparisons with expected m ≥ δr and expected d = o(r). Use a
small fixed p with 2p(1+ceil(log₂(1/p))) ≤ δ/4. The [nested sample
accounting](SHORT_RELEASE.md#paying-the-full-bill) then pays at
most δr/4 expected recursive volume against at least δr/2 expected
reports at large sizes. Neither the row order nor the skips need
be produced. There is no general preparation proof yet.

### A test using price displacement

Order B by true price for analysis. Each partner b at position aᵢ
is at least as dear as gᵢ since all cheaper rows lie in the span of
Pᵢ₋₁. Suppose all but d partners occur at most h positions after
their winner in the full price order, counting an identical label
as distance zero. Skip those d exceptions. A record and the following
nonrecords up to the next record occupy at most h+1 unskipped
positions. Indeed their winners cost at most the record's partner
and at least the record's winner. Thus m ≥ (r−d)/(h+1).
This tolerates exceptional intervals crossing arbitrarily many
prices. A single long interval can otherwise mask all later records.

### Preparing B without knowing a fine partition

Take any hidden partition into consecutive price intervals, with
slice matroid N formed by contracting all preceding intervals in each
block and taking the direct sum. Continue to use price order on B.
Then **the exact number of pairs crossing block boundaries** is

    d = r − r_N(B).

In fact scan the rows in a block over all preceding price blocks.
Their span at entry is the span of the preceding winners, which
already contains all preceding rows. By the transposed test a row
raises rank exactly when its partner is not in a preceding block.
No partner can be in a later block. This counts a pair crossing
many boundaries only once.

Skip the crossing pairs. Every block retaining a pair contributes
at least one record. If the slices have ranks at most h we thus have
m ≥ (r−d)/h, even if a block contains many more than h labels.

Here is a concrete preparation. Obtain any fixed number of coarse
price buckets by selection, or use just one. Form their slice
matroid K. Draw B uniformly from the bases of K by free unweighted
computation. These are bases of M. For every hidden fine partition
refining the buckets, fixed before drawing B, the [uniform basis
bound](../rivals/FACE_BUDGET.md) gives

    E d ≤ √(min(r,n−r) ln(number of K bases / number of N bases) / 2).

Indeed taking slices again within the coarse slices produces N,
by associativity of contraction and restriction on the nested
prefixes. Thus sublinear log ratio and bounded fine ranks suffice
for the recursive criterion on two-base inputs. For a one-step
expected linear comparison guarantee with p of order 1/log n,
a log ratio o(n/log² n) suffices. The method uses no estimates of
the ratio. It can fail to give a useful bound even on easy inputs
if too many bases disappear in the fine split.

[Lean](../../LinearMatroid/ProfileRecords.lean) checks preservation
of a rank gain across the later rows and the simultaneous rank
identity for coloops. The scan, extremal identity and comparison
bound above are written arguments. Run
`python3 -B scripts/check_profile_records.py` to check both
constructions on small binary instances.
