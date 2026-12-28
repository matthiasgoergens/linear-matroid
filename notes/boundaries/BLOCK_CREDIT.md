# Paying only for outsiders

[Queries between two bases](GAP_QUERIES.md) characterise fixed
comparisons for an intermediate set and reduce both endpoints to
disjoint problems whose ranks sum to the gap.

Take a minimum-basis problem in any matroid with a known ordered
sample. Members of one block are cheaper than all members of the
next, but have unknown internal order. There are u other labels.
Use a strict order throughout, with ties broken by ID.

**Theorem.** For every integer D ≥ 1, given the block maxima,
at most 36Du deterministic weight comparisons reduce the problem to

* two ordinary minors per retained block, on disjoint blocks of
  total size at most n, followed by
* one ordinary minor of size at most **(1 + 5/D)u**.

Both minors on one block use the same labels. The second can be
restricted to the answer of the first. See the
[early and late construction](BLOCK_SANDWICH.md). If initial blocks
have size at most s, one can also require every retained block to
have size at most 2s for an extra O(u log(2+D)) comparisons.
Finding initial maxima if needed costs at most n comparisons.

For example D = 20 leaves at most 1.25u labels regardless of the size
of the sample. This matches the residual scaling of the
[sorted chain](../entropy/CHAIN_SANDWICH.md) while allowing unordered interiors.
There is a tradeoff. We bound the size of the residual problem, not
the sum of the rank gaps by 5u/D. Some of the original outsiders
can now be settled locally, paying for larger gaps.

## A fictitious chain for counting

In a pass with v remaining outsiders, order the current blocks
internally by public ID. This requires no comparisons. Run greedy
once with the outsiders first and once with them last. Among block
labels the first winning set is contained in the second. The
difference has size

    r(block labels) + r(outsiders) − r(E) ≤ v.

In every interleaving preserving the fictitious chain, the winning
block labels lie between these sets by the predecessor test.
Hence at most 2^(2v) basis records are needed, accounting for v
outsider bits and at most v variable chain bits. Enumerate all bases
respecting these forced bits. Keep their **full** exchange relations.

Use the two-boundary weighted median probes of
[the block algorithm](BLOCK_SANDWICH.md#searching-without-the-late-basis)
with 3d steps per outsider. The late basis for the ID order is in
the menu. If m of its forecasts are live at the end, weight doubling
gives 3dm ≤ v + 2v, hence dm ≤ v. In particular we never need the
true late basis to have a short description.

Why does this suffice? In each artificial completion the number of
winners in a block is the rank increment across that whole block.
It is invariant under every internal permutation. We analyse the
gaps using IDs, then solve the actual local minors using real
comparisons. **Never fix individual memberships from the ID scans.**

## Deciding which pins to absorb

Start at d = D. As before, pins are outsiders whose possible slot
has become a singleton. Maintain a set of active blocks, initially
all of them, including the empty final slot.

1. After the probes permanently omit any active block with more
   than D times its current size in new pins. Omitted blocks remain
   known sets for the prefixes of later blocks. Never solve one.
2. Let f count pins in still active slots, and g the sum of the
   early-to-late rank gaps on those active blocks. Then

       g ≤ f + m.

   Indeed, use the [last partner proof](BLOCK_SANDWICH.md#the-last-partner-test)
   with T restricted to lost labels in active blocks. For each
   distinct witness x we still have lo(x) ≤ slot(y) ≤ j ≤ hi(x)
   with y in T. A pin therefore witnesses only its own slot.
   This argument allows the active set to depend on the probes.
3. If df ≤ 3u, stop. Leave this last pass's pins external. Otherwise
   absorb all pins, including those in omitted slots, update
   d to ceil(2d/3), and begin a fresh pass.

Only a continuing pass changes the blocks. Since f ≤ u it requires
d ≥ 4, so the new depth is at most 5d/6. Each pass costs at most
6du comparisons and the total is at most 36Du.

## Why cheaper probes suffice later

Let a be the cumulative number of pins absorbed into blocks that
were active at absorption. Even if they are later omitted, keep
counting them. At the start of each pass

    a + 4u/D ≥ 4u/d.

Initially equality holds. Continuing adds more than 3u/d to the
left, and the new right side is at most 6u/d. At stopping we have

    g ≤ f + m ≤ 4u/d ≤ a + 4u/D.

Let h count the contents of each omitted block at the instant of
omission, before adding that pass's pins. Then Dh ≤ u, by charging
to disjoint batches of new pins. At least n−u+a−h labels are in
the final active blocks. All except g of these are settled by
the two local solves. The residual size is at most

    u − a + h + g ≤ u + 5u/D.

This cancellation is why it is safe to decrease the probe depth.
With fixed depth and an absolute gap target, the same ID argument
also gives a 4u/D gap bound in at most D passes using 3D median
steps per outsider and stopping at D times the pin count ≤ u
(without omissions). That version costs O(D²u) probes.

## Optional size cap

After absorption split active blocks exceeding 2s by balanced
median selection recursively until each piece has size at most s.
Keep the old upper endpoint on the last piece, and expand each
remaining outsider interval to cover the subdivisions of its
old slots. The empty final slot can never receive a pin while
remaining active. Omitted blocks need no cuts.

At a split the parent has at most 2s(D+1) labels by the omission
test. Selection through all levels thus costs O(log(2+D)) per
parent label. More than half the parent consists of arrivals since
its birth, when it had at most s labels. These sets of arrivals
are disjoint over splitting episodes. This proves the overhead,
including finding the new maxima. Neither the membership proof
nor the credit invariant requires that old slots stay unsplit.

## Scope and checks

This does not yet yield a linear recurrence from scratch. The
initial block order can be expensive to learn, and the two local
families can both have large volume. The result isolates the cost
of adding outsiders to an already ordered partition.

[Lean](../../LinearMatroid/BlockCredit.lean) checks the weighted bound
given the menu size, the pin endpoint adjustment, credit invariant,
depth accounting and residual arithmetic. The ID scan count uses
[SortedMinor.trim](../../LinearMatroid/SortedMinor.lean). The rank argument,
construction of probe traces, omission bookkeeping and splitting
are written proofs. Run `python3 -B scripts/check_block_sandwich.py` for
the unsplit version on small binary matroids. The checker enumerates
bases and checks exact recovery, including a pair of parallel classes
on opposite sides of the omission threshold.
