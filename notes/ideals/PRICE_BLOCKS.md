# Optimising with hidden prices at block boundaries

[Guarded chunks](GUARD_CHUNKS.md) keep the retirement error additive across rounds and allow far more blocks.

Suppose someone partitions the labels of a matroid into large blocks.
They do **not** tell us the relative prices of the blocks, the cheap
labels inside each one, or even how many we should take from each.
What property of the partition would make it useful?

Here are two sufficient conditions on the **actual** optimum. Both
algorithms are exact even when their hypotheses fail. Only the cost
guarantees depend on the hypotheses. We minimise, break ties by public
ID and count only comparisons of input weights. Structural work may be
exponential. All bounds below are in expectation for each fixed order.

Write G for the true greedy basis. Draw an arrow b → y when b is in G,
y is outside G and replacing b by y gives a basis. In particular b is
cheaper than y. Write w for positive strict positions, unknown to the
algorithm. A price is a gap i after position i. It hits this arrow if

    w(b) ≤ i < w(y).

For a block W let k(W) be the fewest prices hitting every arrow with
exactly one endpoint in W. Both directions count. Equivalently this is
the largest packing of disjoint half-open crossing intervals. Repeatedly
take an interval ending earliest, use its last gap and discard everything
hit. Each subsequent interval starts beyond that gap.

For n labels set

    H = 1 + log* n,  L = ceil(H log₂²(2H)),  P = L ceil(log₂(2L)),  S = P⁸.

We use two [comparison bounds](../general/KEY_SEAL.md) from the written proofs.
An arbitrary prediction with d wrong membership bits can be repaired in
O(n + Pd), without being given d. A matroid of rank r whose labels use
u distinct keys, with public tie breaks, can be solved from scratch in
O(Su + r/P) when u ≤ n. A public sentinel can be processed first for free
by contracting its greedy winners and deleting its losers.

## One price per block

Suppose k(W) ≤ 1 for each of g blocks. Make two local solves per block,
costing C comparisons in total. Then the entire problem costs

    O(C + n + S g log₂(2P)).

In particular this is linear for g ≤ n/P⁹ and linear local solves.
For example the latter are free when each block is independent and its
complement spans. More generally the two local problems may come from
different easy classes. Even for arbitrary blocks of size O(P⁹) with
g = O(n/P⁹), [FLOOD](../general/FLOOD.md) gives C = O(n L(O(P⁹))), writing L(m)
for the above function of size m.

### What the two solves buy

Compute U by greedy on the restriction to W and D by greedy on W after
contracting the whole complement. These are the two extremes of moving
the complement last or first. By diminishing returns

    D ⊆ G ∩ W ⊆ U.

Contract D and delete W minus U, simultaneously over the blocks.
For any such correct fixings the remaining true basis is G restricted
to the live labels. Indeed bases of this minor lift by adding the fixed
winners, and the original optimum is feasible. The arrows at that basis
are exactly the original arrows with both ends live, by the same lifting.

Each surviving winner b in W had an outgoing crossing arrow before
fixing. Otherwise its fundamental cocircuit lay entirely in W. As the
cheapest member it would have won even with the exterior first, putting
it in D. Likewise each surviving loser y in W had an incoming crossing
arrow. Otherwise its fundamental circuit was internal and it would have
lost even in U. Thus all live winners of W are below its hidden gap and
all live losers above. The endpoints witnessing this need no longer be live.

### A condition that works directly

The remaining algorithm needs only these properties.

1. Within each block, true winners form a cheap prefix.
2. For every arrow b → y, b is cheaper than **every loser** in y's
   block, and y is dearer than **every winner** in b's block.

The gap proves (2) for crossing arrows, and (1) proves it for internal
arrows. These conditions survive correct fixings. They also survive
duality with order reversal, which swaps winners and losers and reverses
every arrow. If the conditions hold initially, skip both local solves.
This differs from [packet shifting](../packets/PACKET_SHIFT.md), where the prefix
condition has to hold on other compatible orders too.

### Advance the keys and transfer the wins

While the live size m exceeds max(n/P,16g), use whichever orientation
has rank r ≥ m/2, taking the dual with reversed order if necessary.

* In each nonempty live block of size a find consecutive chunks of size
  ceil(a/8), the last possibly shorter. Learn just their sets and maxima
  by a constant number of linear selections and scans.
* Assign the first chunk a common bottom sentinel. Give each later
  chunk the maximum key of the **preceding** chunk. Solve this proxy
  order exactly, breaking ties by public ID. There are at most 7g real
  keys and every label has been advanced.
* In each chunk after the first, assign each proxy winner y a distinct
  target x in the preceding chunk, using IDs. Mark the **targets** as
  winners in this orientation. Contract the marks, or delete them in
  the original orientation if using the dual. Keep all other labels.

Why can we transfer a win backwards? If x truly lost, y would also
lose by (1). Every b in y's fundamental circuit other than y satisfies

    proxy(b) ≤ w(b) < w(x) ≤ proxy(y)

by (2). So y was spanned before it arrived, a contradiction. This
argument also covers loops. It never asks which neighbour blocked y.

At most m/8 + g proxy winners are in first chunks. Hence at least
3m/8 − g ≥ m/4 distinct labels retire. This count holds even if the
promise fails. In that case still contract or delete all marks, using
the actual rank of the resulting minor next round. Arbitrary sets can
be contracted. Finish by filling in arbitrary bits for the survivors
and **repairing on the original input** with fresh randomness.

The live sizes sum to at most 4n, and there are at most 3 ceil(log₂ P)
rounds since (3/4)³ < 1/2. A round costs O(m + Sg). Under the promise
at most n/P + 16g bits need repair. This proves the bound.

## Hidden exceptions

After any initial correct fixings, allow a hidden set Z of t labels.
Require (1) and (2) only on the induced winners, losers and arrows
outside Z. No identification of Z is needed. Add **O(P⁴ t)** to the
bound above. Thus finding such a partition in linear comparisons with
g ≤ n/P⁹ and t ≤ n/P⁴ in expectation would suffice for arbitrary
matroids. We do not know how to find it.

To see this, suppose e of the previously retired bits were wrong.
Compare the current proxy solve with an imaginary solve that fixes
every retired label correctly and also fixes all live Z correctly.
Use the same orientation and restrict the very same proxy order, even
if some of the keys came from removed labels.

On the surviving clean labels the two proxy answers differ in at most
e + t bits. Indeed, changing one outside fixing from deletion to
contraction can only remove winners by diminishing returns and changes
rank by at most one. Apply this one label at a time with all common
operations performed first. For a newly fixed live label, its actual
proxy bit would reproduce the old answer on the rest, so changing to
the true fixing also costs at most one. These arguments apply in the
dual as well.

There are at most 2t transfers touching Z by injectivity on each side.
Of the rest, at most e + t donors fail to win in the imaginary solve.
Every other transfer is sound by the same circuit argument on the clean
minor. Thus the cumulative error satisfies

    e' ≤ 2e + 3t,    e₀ = 0.

After i rounds e ≤ 3t(2ⁱ − 1) = O(P³t). Repair gives the stated cost.
This is why we assign one target per donor instead of marking everything
before the last winning chunk.

## Several prices per block

Here is a different tradeoff requiring no local matroid solves. For
block sizes a(W), the cost is at most

    O(n + Σ a(W) log₂(2+a(W)) + Sg + PS Σ k(W)).

Sort each block and divide it into consecutive chunks of size S, with
a possibly shorter last chunk. This time **delay** each label to its
own chunk maximum, preserving local order by ties. The proxy has at
most g + n/S keys. Solve it exactly and use its answer as the prediction.

If a true winner b is lost in the proxy, it ceased to be cheapest in
its fundamental cocircuit. Some exchange b → y was therefore reversed.
The local order was preserved, so y is external. Every gap hitting that
arrow lies between b and its chunk maximum, since

    w(b) < w(y) ≤ proxy(y) ≤ proxy(b).

A gap can split only one chunk in a given block. At most S k(W) winners
are lost there. The Hamming error is twice the total losses since both
answers are bases. The repeated-key and repair bounds now give the claim.

### A tree layout

Suppose a supplied subcubic tree has the labels as leaves and every
edge cut has at most k hitting prices at G. Then the cost is

    O(n (log₂(2+k) + log₂(2+H))).

Root at a subdivided edge. Accumulate leaves bottom up, cutting off
each residual subtree as soon as it reaches T = P⁹(1+k) leaves. Each
piece has at most 2T leaves and there are at most n/T cuts. Keep the
final remainder if nonempty. For each piece take the union of the
hitting sets on its incident cuts. Every arrow leaving the piece
crosses at least one of them. Therefore Σ k(W) ≤ 2kn/T, even when a
piece has many boundary edges. Substitute above, sorting outright
when n < T. In particular a one-price bound on tree edges alone need
not give one common price for each piece.

Only this last construction needs a guess for k. If unknown, try
k = 2^(2^j) for j = 0,1,... with comparison budgets a sufficiently
large constant times n(log₂(2+H) + 2^j). To avoid repeatedly paying
the initial term, start with the first j such that 2^j ≥ log₂(2+H).
Restart independently on timeout. From the first sufficient guess
onward the timeout probability is at most 1/4 by Markov's inequality,
so the expected cost is of the same order. One can finish by sorting
when the guess reaches n.

## Proof status

[Lean](../../LinearMatroid/PriceBlocks.lean) checks the oriented gap implication,
the donor argument from fundamental supports, the inverted-edge witness
(use the dual for a lost winner), and the error recurrence. The local
reduction, counting arguments, projection stability, comparison bounds
and layout corollary are written proofs.
