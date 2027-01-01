# A quantile of the cut values suffices for a duel

[Bucket dots](BUCKET_DOTS.md) subtract exchanges spanning a whole bucket from the repair cost and count the probes supplied by boundaries.

Two candidates A,B for the minimum basis differ in d exchanges.
Given m ≤ d arbitrary anchors in A−B, we want to refute at least
one candidate's claim to be within k exchanges of optimality.
Use strict prices, breaking ties publicly. All structural work is free.

[Reserve splitting](RESERVE_SPLIT.md) solves an auxiliary optimisation
problem on two copies of each anchor. We can stop that solver **before
it converges**. The number of still troublesome anchors matters more
than how far their ranks are off.

As usual contract common winners and restrict to the symmetric
difference. Call the resulting matroid M, with complementary bases
Y ∪ Z and X from A,B respectively. Y contains the m anchors. Use
the [directed cut](DUEL_CUT.md) with **all** outsiders X as the
pool, before extracting any common basis. For P ⊆ Y put

    g(P) = max |I| over I ⊆ X independent in both
           M/(Z ∪ P) and M*/(Z ∪ (Y−P)).

Let P_i be the i cheapest anchors. Neither the order nor these cuts
are given. For any integer t ≥ 0 put

    h_t = #{i : 0 ≤ i < m and g(P_i) > t}.

**Theorem.** With expected O((1+t)m) comparisons on each input we
obtain two lower bounds on the two errors, valid under every
completion of the transcript. Their sum is at least

    ceil(m/2) − h_t.

Thus for m = 8k+2 it suffices that at most 2k cuts exceed any fixed
constant to get a linear expected comparison duel. The test knows
whether it succeeded. We can check after each round, without knowing
t or h_t, and stop at the first success. There is also the standard
[general solver](../general/FUTURE_TREES.md) fallback. Running the
two algorithms alternately avoids an extra asymptotic cost.

## A vote from any feasible split

Take a basis of the coloured auxiliary matroid from
[reserve splitting](RESERVE_SPLIT.md#an-auxiliary-optimum-in-place-of-sorting).
It consists of red copies F and blue copies H of anchors, with a
witness X = R ⊔ J such that

    red basis of M     R ∪ F,
    blue basis of M    Z ∪ J ∪ H.

The sets F,H can overlap. We have |F| = |J| and |F|+|H| = m.
In the auxiliary matroid draw an edge from a missing blue copy y
to a selected red copy z if y is strictly cheaper and can replace
z. Let C ⊆ F be the red endpoints. Find C by one batch of set
minima over the possible replacements, comparing each minimum
with its row. There are at most m sets on m keys, so this takes
[expected linear comparisons](../../THEORY.md#verification-and-sampling).

For each x in J take the **dearest** anchor z in F−C on the red
fundamental circuit of x. Use one set maxima batch. Compare x to z
and count a cheap or dear reply. If the set is empty, count a dear
reply without a comparison. Let f and b count the two replies.
Then the errors of A,B are at least

    f,      max(0, b−|C|)

respectively. Here is why.

* For a cheap reply, x wins in M/Z restricted to Y ∪ J. Indeed
  no anchor y cheaper than x can replace x in the blue basis.
  Such a replacement, together with x replacing z in the red basis,
  would move x from J to R and witness the forbidden auxiliary
  exchange z for y. Thus all earlier anchors and the other tested
  labels are spanned by the blue basis minus x.
* For a dear reply, x loses in M/R on Y ∪ J if we promote C to
  the beginning. Its entire red circuit except itself is now
  available, even for an empty target set. Releasing C can give
  at most |C| extra wins to J. All winners outside C persist on
  release, and the rank is fixed.

Apply [local completion](LOCAL_LIST.md) to transfer the two counts.
The guaranteed sum is at least |F|−|C|. None of this requires either
colour scan to be optimal.

More generally take any vertex cover with red part C and blue part
D. Use exactly the same targets. Temporarily delete D in the cheap
test, losing at most |D| wins on restoration. The resulting sum is
at least |F|−|C|−|D|. This applies even to the smaller graph keeping
only exchanges witnessed by moving a single x from J to R. It
suffices to search that graph for C as well.

## Why a few rounds suffice when few cuts are high

Start with the all-red basis, feasible by the common basis argument
in [directed cuts](DUEL_CUT.md). Use red first within each key.
For a paired prefix P, the auxiliary rank minus |P| is exactly g(P).
Indeed by matroid intersection and the dual rank formula,

    g(P) = min over S ⊆ X of
           r_M(Z ∪ P ∪ S) + r_M(P ∪ S) − |Z| − |S| − |P|.

The matroid union rank formula gives the same expression for the
auxiliary deficit. In that formula retain S from X in the rank sum,
pay one for each omitted member of X, then subtract |X|+|Z| for
contraction. All of Z and both copies of P may be included in the
rank sum since each is usable in only one colour, increasing rank
by at most its omission cost.

Run t [prefix repair](../repair/PREFIX_REPAIR.md) updates on the
auxiliary basis, keeping the full ground set. In each round each
row nominates the cheapest possible replacement including itself.
Replace the dearest nominator of each distinct nominee. This costs
expected O(m) comparisons and fills at least one missing place at
every deficient prefix simultaneously.

Number the keys from 1. Call key i bad if g(P_{i−1}) > t.
Immediately before any good key the current basis fills the prefix
to rank. It does so just after that key's red copy as well, because
the original all-red deficit cannot increase at a red copy.

1. Every target in C is bad. Otherwise an improving exchange would
   add one more member to an already full preceding prefix.
2. Every blue-only key in the current basis is bad. At a good key
   where red is absent, the two tight counts imply red gives no
   rank increment. In the exact greedy scan a blue win implies a
   red win at the same key by the [scan inclusion](RESERVE_SPLIT.md#why-there-are-enough-tests).
   Thus blue gives no increment either. Independence forbids taking
   blue on top of a full preceding prefix.

These two sets of bad keys are disjoint. Writing a for the number
of blue-only keys, we have |C|+a ≤ h_t and m ≤ 2|F|+a. This yields
the claimed bound. The algorithm never pays to locate the bad keys.

## A separation between stopping and finishing

Take m = 10k, k ≥ 2, all labels of the first basis as anchors.
Use a direct sum of one uniform block of rank 2k and 4k uniform
blocks of rank two, each on twice its rank. Order anchors block by
block with 2k small blocks on either side of the large one. Within
a block of rank r the cut contribution for i of its anchors is
min(i,r−i). Thus the maximum over arbitrary sets is m/2, the
actual median cut gives only k votes, and h_1 = 2k−3.
One repair round already suffices for the theorem.

Finishing these particular updates takes k rounds. On the large
block the auxiliary matroid is uniform of rank 2k on 4k copies
(any split of the required sizes works). Every changing round
there inserts just one new copy, the first missing one. The other
blocks cannot help across direct summands. This example separates
the guarantees of the tests. Direct sums of uniforms are of course
easy to solve separately.

The open regime includes cuts that stay above every constant on
most of the order but never get above 2k. The argument does not
give linear comparisons in general.

## Checks

[TailVotes.lean](../../LinearMatroid/TailVotes.lean) checks the
two exceptional-key implications from the rank bounds, the cost of
releasing contractions using greedy tallies, and the vote arithmetic.
The union identity and transfer of an exchange between the two
bases are written proofs.

[Finite checks](../../scripts/check_tail_votes.py) enumerate coloured
bases and their witnesses, compare the cut formula with the actual
prefix ranks and run every repair round. They check 2,296 witness
splits and 182,004 assignments of slots to tested outsiders across
797 binary and Vámos rank table pairs. Within a slot the counts use
label order, since the total rank gain of the slot is fixed.
