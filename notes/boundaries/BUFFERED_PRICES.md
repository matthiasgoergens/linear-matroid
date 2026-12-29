# Buffered price search for a small exceptional set

Let n labels have hidden distinct positions 1,…,n. A public menu
of at most 2^h records assigns a gap price p(x) in 0,…,n to each
label. Fix 1 ≤ m ≤ n. In deterministic

    O(n (log₂(2n/m) + h/m))

comparisons learn a transcript with the following guarantee for
**every record**. Outside at most floor(m/2) labels per record,
all pairs satisfying

    position(x) ≤ p(x) ≤ p(y) < position(y)

are certified in the indicated order. This extends the
[price chain](../prices/PRICE_CHAIN.md). Its ordinary insertion tree
costs n bits even for a small menu. Here we only expose a separator
when a buffer fills. This is useful for [exact frontier repair](FRONTIER_REPAIR.md).

## Keep a sparse chain

Set t = ceil(n/m). Maintain a sorted chain of separators, initially
empty, with a buffer of retained labels in each gap. Each arriving
label is either omitted permanently or retained in its true gap.
Whenever a buffer reaches 2t+1, find its median and split it around
that separator into two buffers of size t. There are at most m splits
since after the first every gap contains at least t retained labels.
Even sorting each overflowing buffer costs O(n log₂(2t)) in total.
At the end sort the remaining buffers within their gaps too.

Only separators matter during search. For every record guess the
ordered binary tree of separator insertions, with their absolute
positions in inorder. Shapes cost O(m) bits by preorder with nulls
and the position set O(m log₂(2n/m)) by subset indexing. On a split
expose the root of that gap's subtree, discarding incompatible guesses.
Every actual run has a correct tree guess available for each record,
even when retention depends on earlier guesses.

## Find the right gaps

Give all initial guesses mass one. Choose b a sufficiently large
constant times ceil(log₂(2n/m) + h/m). Let F = 2^b and
D = ceil(n/m) F. For x each guess forecasts the number of current
separator positions at most p(x). Sweep slots in order, marking
a slot whenever accumulated forecast mass exceeds total mass / D,
then resetting the accumulator. Fewer than D marks result, and every
unmarked run has mass at most total mass / D.

Binary search the marked slots for x's true insertion slot, testing
against their bounding separators. This costs O(b) comparisons.
On equality retain x. Otherwise omit it and multiply by F the mass
of guesses forecasting inside the unmarked run containing its slot.
Total mass grows by at most 1 + m/n per arrival. Hence for any
record with the actual tree, the number of omitted labels whose
forecast slot equalled their true slot at insertion is at most

    (h + O(m log₂(2n/m)) + m log₂ e) / b.

For every other omission a permanent separator lies between its
position and its price. If position(x) ≤ p(x) there is a separator
strictly after x through p(x). In the opposite case one lies strictly
after p(x) before x.

## Certify the comparisons

Use the final **separator** chain, ignoring the other retained
labels as anchors. Enumerate the original records and all guesses
of absolute separator positions. For each omitted label forecast
both neighbouring separators around its price, using blanks at the
ends. Use the [sorted row lemma](../prices/CHAIN_PROBE.md#the-row-lemma)
with a small change. Probe to depth ceil(log₂ D), then give F extra
copies per surviving copy. The unresolved mass before boosting is
at most 1/D of the total, so mass grows by at most 1 + m/n per row.
The same calculation with 2n rows gives at most

    (h + O(m log₂(2n/m)) + 2m log₂ e) / b

unresolved forecasts per record with true separator positions.
Take b large enough that both loss bounds sum to at most m/2.

Two retained labels are sorted. For an omitted left endpoint the
last separator through its price is certified dearer, and for an
omitted right endpoint the first separator beyond its price is
certified cheaper. These witnesses occur in order when both are
needed. If one endpoint was retained its known place among the
separators suffices. This proves the simultaneous claim.

In particular changing the allowed loss from n to m costs logarithmic
overhead in n/m when h = O(m log₂(2n/m)). No random arrival assumption
is needed.
