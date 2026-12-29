# Every small projection would identify the row

[Saving one comparison](LAST_BIT.md) strengthens the entropy bound to singleton leaves with probability tending to one, even allowing some membership mistakes.

Assume the expected linear comparison conjecture fails. Fix a positive
integer L. There would be a sequence of n-label matroids and public
tables of K = 2^(Ln) distinct orders, with a uniform hidden row, having
the following properties **simultaneously**.

1. There is a number t = o(n) such that the order on **any t labels**
   determines the row uniquely. We can name the labels after reading
   the table. Even if all comparisons have to stay within that set,
   we can identify the row in at most Ln + 2t comparisons on every
   input.
2. Every exact solver of expected cost O(n) on the table leaves
   **o(n) bits of uncertainty about the row**, given the comparisons
   and its private coins. In particular even the best expected cost
   for the basis, with no restrictions on comparison endpoints, is
   Ln + o(n). So is the best worst-case cost.
3. Number the rows by Ln-bit strings as specified below. Give a solver
   answers to h independent parity questions about the row number,
   for free. For **every** such system and **every** answer vector,
   the optimal expected comparison cost on the resulting uniform
   list is

       Ln − h + o(n).

   The additive estimate is uniform in h. We can choose the equations
   adaptively from earlier parity answers. With a budget of h parity
   questions interleaved arbitrarily with comparisons the same cost
   formula holds in expectation over the original table.

The parity questions are extra power for the lower bound. They are
unavailable in the original comparison model. In particular the
statement concerns one chosen numbering. If we could renumber after
seeing the answers we wanted to predict, even an individual address
bit could be correlated with membership.

The result sharpens the [table cutoff](TABLE_CUTOFF.md) by closing
the additive 2n gap and making the information statement independent
of constant factors in the solver's linear cost. It does not assert
that a full greedy answer itself has Ln bits. For L > 1 this would
be impossible.

## Separate all suborders

Use the construction of the cutoff, including its local record price
a tending to zero on the original m labels. Change the definition of a
close row. Put ξ = a^(1/3). A row is close to a centre when the two
have any common subsequence of length at least ξm. We can also allow
that subsequence to run backwards. Use a removal threshold 2^(−6Lm)
as before.

For any menu of at most 2^(6Lm) centres include both directions.
Use [singleton bucket recovery](../entropy/BUCKET_RETRY.md) at retry
parameter ⌈4/ξ⌉. It costs O_L(m/ξ). For any close row we recover a
certified sorted chain containing at least 3ξm/4 of the common
subsequence. We can use the full centre as the proposal because the
recovery guarantee applies on arbitrary correct subsequences.

Now use [chain sandwich](../entropy/CHAIN_SANDWICH.md) at parameter
⌈12/ξ⌉. This costs at most another O(m/ξ) and certifies membership
on the chain except for at most ξm/4 labels. Thus on the union of
the neighbourhoods we certify at least ξm/2 labels. This step works
even when the chain is independent and coindependent, where scanning
the two extreme orders alone could certify nothing.

Consequently the removed mass ρ is O_L(a/ξ²) = O_L(ξ) by the
[record certificate price](LOCAL_RECORD.md). In the cutoff cleanup
replace β = √a by β = √ξ. The same capped-policy calculation gives

    0.0035 E q + (β−2a)c ≤ 3ρm/(1−ρ).

Again E q and c are o(m), so choose a leaf of depth o(m), with
n=m−o(m) labels left and mass at least 2^(−m) under the retained
law. The leaf law Q satisfies the cutoff's local comparison price
(6) with this β. Every common subsequence in a projection is still
a common subsequence before projecting. Hence for any fixed centre
on these n labels, extending it arbitrarily gives a bound
2^(m+1−6Lm) on Q-mass agreeing with it on any t = ⌈ξm⌉ labels,
in either direction. This is one bound for the union over all sets.

Draw the K rows independently from Q. As before the union bound on
pairs tends to zero. Therefore **every** restriction to t labels is
injective at once. This also implies the previous separation test
for any fixed number of streams, by the pigeonhole principle.

## Insertion on the projection

Take any subtable of at most 2^d rows. Insert the t labels in any
fixed ID order. At each stage let T be the number of rows still
possible. Discard impossible insertion gaps. Give a gap accounting
for M rows, with J rows in earlier gaps, the code length and index

    k = floor(log₂(floor(T/M))) + 2,
    i = ceil(J 2^k / T).

Indeed 2T ≤ M 2^k ≤ 4T. The dyadic cell [i,i+1) scaled by 2^(−k)
therefore fits inside [J,J+M) scaled by 1/T. The cells are disjoint
and in gap order. Use their binary prefixes in a trie, suppressing
unary branches. Each remaining split separates earlier from later
gaps, a single comparison with a previously placed label.
Multiplying M 2^k ≤ 4T down the path telescopes since M is the
next T and the final count is one by injectivity. The depth is at
most d + 2t. This works with any posterior list, uniformly in the
chosen labels. [Lean](../../LinearMatroid/RowCode.lean) verifies the
integer cell containment and path bound.

## Make the same table work after advice

Assign the independent draws to the binary addresses in advance.
For every affine subspace F of addresses and every conjunction S
of comparison outcomes, count the rows in F satisfying S. The count
has mean |F| Q(S). Whenever the empirical count is at least n¹²,
require that the relative count error and absolute error in every
conditional membership probability are O(n⁻³), the probabilities
being compared to Q given S. This is exactly the concentration step
of [the cutoff](TABLE_CUTOFF.md#pass-to-uniform-rows-at-every-large-leaf),
now on |F| independent draws. There are at most 2^O_L(n²) choices
of F, since at most Ln independent equations suffice, and at most
3^(n²) conjunctions S. The same exp(−Ω(n⁶)) tails suffice. Choose
a separated table passing all tests.

Start in any affine subspace F₀ of size 2^d. A path of a deterministic
mixed strategy corresponds to an affine F inside F₀ and a conjunction
S. In the reference experiment draw an independent uniform address
in F₀ and a Q order. The path has probability

    |F| Q(S) / |F₀|.

This is true even for adaptive queries. The path specifies all the
questions. Conditional on it the reference membership probabilities
are precisely those for Q given S. In the reference experiment parity
answers are just private randomness for a comparison strategy.

Stop upon falling below n¹² rows. On all remaining internal nodes the
two masses agree to vanishing relative error. On each large leaf
they also agree, and the bit probabilities are close. Therefore
exactly the [leaf reward transfer](TABLE_CUTOFF.md#pass-to-uniform-rows-at-every-large-leaf)
applies, charging only comparison nodes. In detail, if q guesses
have conditional mean v errors on the table and u in the reference
experiment, retain only leaves with q ≥ 12v. Then

    166(q−12v) ≤ 170q−2001u.

The right side is nonnegative there. Twice the reference mass
dominates each retained table mass, and twice the table cost
dominates the reference comparison cost. Apply (6) with no guesses
on other leaves. Thus the mean reward for reports on large leaves
is at most O(β) times mean comparisons, independently of the number
of parity questions. If F₀ itself is small this holds vacuously.

## Counting what remains unknown

An exact solver of mean comparison cost c = O_L(n) can report q=n
on large terminal leaves. Thus their total probability is O(β c/n).
On small leaves the log of the posterior list size is at most
12 log₂ n. On a large leaf it is at most d. The expected remaining
entropy, including the private tape in the conditioning, is at most

    12 log₂ n + O(β c d/n) = o(n).

The tape starts independent of the row. Given the tape, transcript
leaves form a binary prefix code, so the expected total number of
questions is at least d − o(n). This proves the second claim with
d = Ln. It also gives the lower bound for any fixed h free equations
with d = Ln−h. Larger mean costs than Ln+2t already suffice for
these lower bounds. In the interleaved version start with d=Ln and
subtract at most h for the parity queries. Upper bounds in both
settings follow by the insertion code on the remaining list, taking
the h questions first if the strategy chooses them.

## A target for an upper bound

For **one** L, on all such separated tables, it would suffice to
find an exact strategy costing O_L(n) that leaves Ω(n) bits of row
entropy on average. There is no restriction on its constant compared
with L. Equivalently, with probability bounded below, keep an
exponential number of rows possible at termination. The unrestricted
linear conjecture would itself supply such a strategy for large L,
since one comparison carries at most one bit. The open issue is
finding the strategy from the matroid structure. The projection and
advice arguments above are written proofs.
