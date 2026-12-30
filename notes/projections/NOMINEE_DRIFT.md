# A failed batch forces a matching of intervening winners

[A geometric tail](NOMINEE_TAIL.md) allows choosing the worst group order after seeing the entire sample when matching against final deadlines.

Suppose a thousand rows all nominate the same winner. Release a
random two thirds of them. What happens to the other third?

In expectation, all but two of those remaining rows can now point
to **different newly won labels strictly between their old and new
nominees**. This holds for a single group in isolation. It also
works across the entire basis, with one common sample and no reuse
of labels. It gives a criterion for linear comparisons based on
matching failure. The algorithm only runs the first batch.

## The experiment

Fix a basis B of q rows, with all labels in strict cheap-first order.
For S ⊆ B write F(S) for the greedy answer after contracting B − S,
excluding the contractions. This set grows by inclusion and has size
|S|. For i outside S let xᵢ(S) be the one new label in F(S+i).
These [nominees](RELEASE_OVERLAP.md) are certified global winners.

Start at **any** S. Form the groups G of remaining rows with a common
nominee. Write V for the set of distinct nominees and v for its size.
Choose any order of the groups, even using the true prices. Now
release each remaining row independently with probability 2/3,
obtaining T ⊇ S. In group order let R start at S and update
R' = R ∪ (G ∩ T), assigning the group its private supply

    Y_G = (F(R') − F(R)) − V.

Then set R to R' and continue. The supplies are disjoint. Match
each i in G − T to a distinct y in Y_G satisfying

    xᵢ(S) < y < xᵢ(R').

The right endpoint can only get more expensive on passing to T.
One can therefore use xᵢ(T) instead. Let D be the minimum number of
unmatched rows with the stronger, group-specific endpoints.

**Theorem.** Conditional on the order, B, S and the chosen group order,

    E D ≤ 2v.                                                   (1)

Within a group the left endpoint is common. Thus D has an explicit
formula. For each group take the largest positive shortfall, or zero,
over price cutoffs z,

    #{i ∈ G − T with xᵢ(R') ≤ z} − #{y ∈ Y_G with y < z}.

Sum these maxima. Indeed every supply label is dearer than the initial
nominee, as shown below. The possible neighbourhoods are nested, so
the formula follows by matching in order of increasing deadlines.
In particular the cutoffs witnessing failure may be chosen **after**
the entire experiment. The group order must be chosen before the
second sample, or adaptively without inspecting any unprocessed coins.

## Proof

When additional rows are released, a remaining row's nominee can
only move later. At a price prefix P, with D the other contractions,
the nominee of i is in P exactly when

    rank(P ∪ D + i) = rank(P ∪ D).

Subtract the two prefix counts in greedy, using independence of the
rows. Spanning persists when D grows. This proves the direction
claimed since releases shrink D. Also if the nominee is elected by
another row's release, it can never be nominated again.

Process the groups in their chosen order. In each group repeatedly
inspect the untested row with the **cheapest current nominee**, then
reveal its independent coin. A yes releases that row, adding the
nominee to F. A no leaves it contracted and removes it from further
testing. The scan is for analysis and can use full price information.

For each yes put the new winner in a pool local to the group.
For each no take any available winner from this pool, removing it,
or count a miss if the pool is empty. At the instant of a yes,
every other untested nominee in the group is at least as expensive.
Immediately afterwards every such nominee is strictly dearer because
the elected label cannot be nominated again. Thus a match is strictly
below the row's deadline. Every pooled label is at least the initial
group nominee. At the end discard all matches using V, losing at most
v across the entire scan. This makes the lower inequality strict and
leaves precisely the allowed supply for each group.

A group with b winners in its pool has expected future misses at most
2⁻ᵇ, even if we stop adaptively before revealing the next coin. This
follows by backwards induction. For b positive the bound is preserved
by averaging 2⁻⁽ᵇ⁻¹⁾ and 2⁻⁽ᵇ⁺¹⁾ with weights 1/3 and 2/3. At zero
the average is (1+1)/3 + (2/3)/2 = 1, including the immediate miss.
Starting each group empty costs at most v in expectation, proving (1).

## What would settle the general problem

On every [two-base instance](PARTIAL_STEP.md) choose B in expected
O(q) comparisons. Draw S independently at rate 1/1024. It suffices
to show that for some allowed group ordering,

    E D ≥ q/10.                                                 (2)

This averages over the preparation and both samples for each fixed
input. The algorithm needs no second draw, matching, group order or
estimate of D. Solve F(S) and run the usual one-row nominations.
By (1) the latter alone certify at least q/20 distinct new winners
in expectation. Ten [nested halvings](RELEASE_OVERLAP.md#paying-for-the-exact-projection)
cost expected O(q) local comparisons and at most 22q/1024 expected
recursive volume. Twice this volume fits inside q/20. Contract the
winners or delete corresponding losers in the reversed dual, using
the two-base reduction with artificial copies last. That reduction
has current size at most 4q and every decision is real. Summing over
the successive steps gives O(n) local expected comparisons and at
most n/2 expected child size. Generate the recursion with mathematical
answers first and sum over generations for expected O(n) comparisons.

Conversely a linear solver could choose the optimum as B. Every
remaining row then nominates itself at both ends, so all remaining
rows are unmatched, with expectation (1023/1024)q/3. The open
part is finding a cheap preparation for (2) without already knowing
the answer. The [unread coin test](PACKET_PROBE.md) studies the
opposite perturbation, forcing extra contractions.

This test can count many failures even when **every nominee moves**.
For instance take a direct sum of copies of the rank-two uniform
matroid on four labels, with both outsiders first in each copy.
Start at S empty. Whenever exactly one row in a copy is released,
the other row changes nominee but has no intervening winner in its
group. This gives 4/9 expected failures per copy. At the other extreme,
on one large uniform matroid with outsiders first, (1) bounds the
expected shortfall by two whenever S is proper. Selection can choose
a much better B there.

## A bound at other sampling rates

Independently release each remaining row with probability 1/(c+1),
c a positive integer. For each old nominee take the interval starting
there and containing the next h−1 global winners as well, truncating
at the end. Let M be the number of remaining rows whose final nominee
still lies in their interval. Then

    E M ≤ c h v,
    Pr[M ≥ m] ≤ 2^(hv) (1+1/(2c))^(−m).

Inspect rows in any order. Mark a test before its coin if the current
nominee is still in its interval. Every row counted by M had a marked
no. There are at most hv marked yeses because each elects a distinct
winner in the union. With N marked noes and K marked yeses, conditional
expectation gives E N = c E K. Multiplying by 1+1/(2c) at a marked no
and 1/2 at a marked yes preserves mean one, proving the tail bound.
For example at c=1, if q/5 rows in expectation advance by at most
three winner positions and remain contracted, then E v ≥ q/20
and the same recursion works.

## Checks

[NomineeDrift.lean](../../LinearMatroid/NomineeDrift.lean) proves the
prefix criterion and monotonicity from the rank interface, the stopped
walk estimate, interval arithmetic, the marked test identities and the
numerical recursion budgets. The scan construction, matching argument
and recursive assembly are written proofs.
[The checker](../../scripts/check_nominee_drift.py) tests the private
supplies and strict matches on 48,121 draws through four labels and
18,225 draws on seeded binary instances of rank six. It sums the exact
conditional cost of the constructed matching for each starting sample.
