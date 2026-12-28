# How much information does choosing the rows require?

On the binary [affine orders](../prediction/AFFINE_ORDER.md), even a fixed
advantage over guessing the membership bits costs **Ω(log² n) bits**
of information in the sense of message length. On the same family,
choosing useful [blocker assignments](BLOCKER_HALL.md) costs this
much even if the algorithm need only specify the rows. The actual
minima are computed afterwards for free in this lower bound.

Write n = 2^m for odd m. Labels are binary m-vectors. The matroid
uses the evaluation columns of square-free monomials of degree at
most (m−1)/2. Sort by the hidden lexicographic keys Ux+b, with U
uniform invertible and b uniform independent. The greedy basis G
consists precisely of the labels whose keys have a majority of zeros.
The [earlier proof](../prediction/AFFINE_ORDER.md#labels-columns-and-orders) also
gives exact recovery on the promise in m(m+1) comparisons.

Combining independent copies raises the required preparation to
[Ω(N) bits on connected binary instances](#linear-preparation-on-connected-binary-matroids).
The constants of that construction depend on the desired coverage
and blocker parameters.

## Statements

Fix C, c, L and δ positive constants, with c,L positive integers.
An adviser sees the entire order and chooses at most Cn sets called
rows. It may use any public dictionary of 2^o(m²) families. For
each j from 1 to L write Tⱼ for the **union** of the first j labels
of each row, taking the whole row if shorter. Set T₀ empty.

With probability tending to one, simultaneously for every family
in the dictionary and every j,

    | |Tⱼ ∩ G| − |Tⱼ − G| | = o(n).                            (1)

Consequently no such adviser can with constant probability obtain
both |T_L| ≥ δn and the blocker condition with capacity c and
q ≤ δn/(192 (96c)^L), even just on the actual order. Indeed every
label of Tⱼ is exposed by suspending Tⱼ₋₁. Hence

    |Tⱼ| ≤ 2 |Tⱼ − G| + o(n) ≤ 2c |Tⱼ₋₁| + 2q + o(n).

Iterating gives |T_L| ≤ (2c)^L (2q + o(n)), a contradiction.
The same argument works in reversed dual polarity by complementing
the keys. Thus Ω(m²) expected preliminary comparisons are needed
for constant success probability. Fix public coins and truncate
any o(m²) expected preparation at a larger o(m²) budget with
vanishing timeout probability. Its transcripts form such a dictionary,
with uniform bounds independent of the coins. Conversely, knowing G
one can use singleton rows for its winners. This converse is for
the actual-order condition.

This is a restriction on **preparing nominations**, not on decoding
arbitrary data from their identities. In particular individual replies
can encode information that their union discards. Since log² n is
sublinear, this leaves ample room for the general linear conjecture.

## 1. A fixed guess is very unlikely to correlate

Use signs +1 for winners, −1 for losers. For any fixed function g
on labels with |g| ≤ 1 and any fixed ε > 0,

    Pr[ |Eₓ g(x) Maj(Ux+b)| ≥ ε ] ≤ 2^(−Ω_ε(m²)),              (2)

where x is uniform and Maj is the sign of the majority of zeros.
This alone proves the message lower bound for predicting even
(1/2+ε)n bits correctly in expectation. Use ±1 guesses and a union
bound, then boundedness of the fraction correct. Random messages
and expected lengths are handled by the same truncation as above.

Here are details using only elementary Fourier estimates. The
characters (−1)^(v·x) form an orthonormal basis by cancellation.
Squared coefficients therefore sum to the mean square. Translation
only changes signs and composition with U sends frequency v to Uᵀv.

**Truncate majority.** For any fixed ε choose a constant D so
the norm of the part of Maj above degree D is at most ε/4 for
large m. To see this, independently flip each input bit at a small
fixed rate p. The signed sum of the bits changes by a variable
of mean zero and variance 4pm. Its original absolute value is
within h√m of zero with probability O(h+1/√m) by the central
binomial bound. Outside this event a sign change has probability
at most 4p/h² by Chebyshev. Take h small and then p small.
The expected product of the two majorities is the sum of squared
coefficients weighted by (1−2p)^degree, by orthogonality.
Take D large enough that weights above D are at most 1/2.
This bounds the squared tail by four times the sign-change
probability, as required.

**Recover many independent frequency pairs.** Let A be the nonzero
frequencies of weight at most D, with N = |A| ≤ m^O(D).
The mean coefficient of Maj is zero. Form the public list B of
frequencies where the absolute coefficient of g is at least
ε/(4√N). Its size is at most 16N/ε². By Cauchy–Schwarz the terms
of A mapped outside B contribute at most ε/4. Therefore on the
event in (2), the frequencies in A mapped into B carry at least
ε²/4 of the squared Fourier mass of Maj.

These frequencies span dimension Ω_ε(m). Indeed in any dimension-r
subspace some r coordinate positions distinguish its vectors.
At weight k it therefore contains at most

    Σ_{i=0}^k binom(r,i)

vectors, since restriction cannot increase weight. For 1 ≤ k ≤ D
this is at most an O_D((r+1)/m) fraction of the entire weight
layer. Coefficients of Maj are constant within each layer by
symmetry, proving the assertion.

Choose l = floor(γm) independent such vectors, with γ > 0 a
sufficiently small constant below 1/2. There are at most (N|B|)^l
lists of proposed pairs. Under a uniform invertible transformation
the successive images of independent vectors are uniform outside
the previous span. The probability of any specified list is at
most 2^(−(m−1)l). This proves (2).

## 2. Compressing the union of minima

It remains to show that looking up the Tⱼ after the advice cannot
evade (2). Put s equal to the log of the dictionary size. Choose
an integer t with

    t = o(m),     t² ≫ s + m,     K = 2^t,

where ≫ here means the ratio tends to infinity. We give a description
using O(mt) additional bits that approximates all Tⱼ within o(n)
labels simultaneously. The probability of failure per fixed family
is 2^(−Ω(t²)). A union bound thus suffices before the adviser chooses.

For probability estimates first draw the m affine output bits
independently and uniformly, allowing singular U. Conditioning on
invertibility costs at most a constant factor since the probability
is the product of 1−2^(−i) for i from 1 to m, bounded below by 1/4.
Use public ties by label for the unconditioned experiment.

**Large candidate sets.** Send the first t affine bits as functions
on the input, costing t(m+1) bits. For each row and each valid
position j ≤ L, track the bucket containing its jth label as the
prefix grows. Its identity as a bucket, including the local index
within it, is determined by the bits so far. If the current bucket
has more than K labels, a fresh bit sends fewer than L of them
to zero with probability O(1/K). Indeed its values on distinct
points are pairwise independent fair bits, so apply Chebyshev.

As long as the bucket remains large, the jth label can take a
one only on such a failure. The probability of ending large with
at least t/4 ones is at most

    2^t (O(1/K))^ceil(t/4).

For each prescribed set of failure times use successive conditioning.
Union bound over at most CnL requests. Except with probability
2^(−Ω(t²)), every request still large selects a label with fewer
than t/4 ones in its prefix. On invertible maps all these labels
together number o(n), by the binomial tail. Ignore these requests.
This is where counting distinct labels matters.

**Small candidate sets.** Conditional on the first t bits, each
remaining request has at most K candidates. Send the next 5t
affine bits. For a candidate pair tied through these 6t bits,
call the first coordinate separating them its position, ignoring
pairs never separated. We claim some set of at most t positions
covers all such pairs in all but n/t requests, except with
probability 2^(−Ω(t²)).

Suppose the claim fails. Sample t requests independently and
uniformly with replacement. At each step we can choose a pair
with a fresh position with conditional probability at least
1/(CLt), since even the positions chosen so far leave more than
n/t requests uncovered. Thus the probability of finding t such
pairs, conditional on this bad map, is at least (CLt)^(−t).
If there are no small requests the claim is immediate.

Conversely fix the sampled requests before drawing the remaining
bits. There are at most K^(2t) pair lists. Their input differences
must be linearly independent, since their images have distinct
first one positions. In any nonempty xor the earliest such one
survives. For independent input differences the next 5t linear
rows annihilate them all with probability 2^(−5t²), since each
row faces t independent equations. Hence the probability of a bad
map is at most

    (CLt)^t K^(2t) 2^(−5t²) = 2^(−Ω(t²)).

Send the chosen positions and their complete affine bits in
O(mt) bits. Sort each small bucket by the retained coordinates
in original order with public tie breaks. On an invertible map
every pair in a covered request has its first differing coordinate
retained. Thus at most n/t requests return a wrong label. No list
of their identities is needed. Replacing one returned label changes
a union by at most two labels.

There are at most 2^(s+O(mt)) possible decoded lists of unions.
Apply (2) to their indicators for each fixed positive ε. The
approximation changes the normalised correlation by o(1).
This proves (1).

## Linear preparation on connected binary matroids

Fix C,c,L,δ as before. There are connected simple cosimple binary
matroids on N labels supplied as two disjoint bases where choosing
successful rows with constant probability requires **Ω(N) bits**,
even in either polarity. They have linear-comparison exact algorithms
on all orders. Thus the preliminary comparison allowance in the row
criterion is necessary at its stated scale.

First take b independent copies of the affine example of size n,
in consecutive public blocks, N = bn. For a fixed j ≤ L, intersect
each proposed global row with just the first j blocks it meets.
These intersections suffice because all later labels have at least
j predecessors in the row. In each contributing block we need an
initial segment of a known length at most j, determined by the
preceding intersection sizes. The single-copy proof of (1) works
unchanged with different prescribed lengths per row, since it
compresses individual requested positions before taking the union.

Put ε = δ/(16(2c)^L). At most εb blocks receive more than
CLn/ε intersections. On any other block the expected absolute
imbalance of the resulting union is at most εn for all sufficiently
large odd m, uniformly over the fixed choices, by (1) and boundedness.
Now **fix** such m and let b grow. For any fixed global family,
the absolute imbalances in units of n are independent variables in
[0,1] with total mean at most 2εb. The probability of a sum above
4εb is exponentially small in b. For instance use
E exp(X) ≤ 1+(e−1) E X and multiply. This holds in reverse as well,
processing blocks backwards and complementing the key bits.
A union bound over both directions, L sizes and any dictionary
of 2^o(N) families works since n is fixed.

To connect the blocks take basis coordinates [I | A] in each,
using the standard-order winners and their complement. Both are
bases by reversal of that order. Each block is connected, simple
and cosimple for m ≥ 3. Indeed the affine symmetries act transitively
on ordered pairs of distinct labels, by extending any nonzero
difference to a basis. Parallelism or series equivalence of one
pair would force rank or corank one, and a circuit of size at least
two makes every pair lie in some circuit.

In the direct sum change just one nonidentity column in the last
block by adding one identity column from each other block. The
second basis matrix stays block triangular with invertible diagonal
blocks. The fundamental graph retains every internal edge and now
connects all blocks, so the matroid is connected. Nonidentity columns
retain weight at least two and stay distinct, since their original
within-block restrictions are unchanged and the changed column
meets multiple blocks. Rows likewise retain weight at least two
and stay distinct, since each has at least two entries in its own
block and at most one elsewhere. The dual representation [Aᵀ | I]
therefore gives cosimplicity too.

Deleting the changed label gives identical matroids. Restoring it
to either can displace at most one winner of the deletion, so
the two full answers differ in at most two bits. The imbalance of
any union changes by at most four. Consequently on the connected
matroid we have simultaneously

    |Tⱼ| ≤ 2 |Tⱼ − G| + 4εN + 4

with high probability for every family in the dictionary, in either
polarity. Substitution in the recurrence above yields
|T_L| ≤ (2c)^L (2q + 4εN + 4) < δN for large b at the stated q.
This proves the linear lower bound by truncation as before.
To optimise exactly, sort each constant-size block after deleting
the changed label, solve each, then restore the label by a single
fundamental circuit maximum. This works on every order.

## Scope

[AffineRows.lean](../../LinearMatroid/AffineRows.lean) checks the xor
witness for independence, invariance under omission of common
prefix bits, and the coverage recurrence. [AffineOrder.lean](../../LinearMatroid/AffineOrder.lean)
contains the underlying greedy rule. The Fourier estimates, random
encoding, and reduction to the advice bound are written proofs.
