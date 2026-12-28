# A distribution of competing blocks that tests every completion

[Degree replay](LOAD_REPLAY.md) tries to find a few completions of
the comparisons that help recover the hidden blocks. Here is a way
to use **all** completions simultaneously. The price is that we need
a quantitative gap. A single exchange can distinguish two very
different blocks without giving a large gap.

Write H = 1 + log* n, c = ceil(log₂(16H)). For integer t ≥ 1 the
following predictor costs O(t n H c) expected comparisons. Unless
its error certificate is small or an event of probability at most
1/1024 occurs, there is **one distribution** on competing blocks
such that for **every** consistent completion Q,

    E[slack(Q,C) / |B △ C|] < 1/(64t).

Here B is a true closed block at a node of the prediction, C a
possible replacement, and slack counts missing winners in C in a
local optimisation defined below. Each term is nonnegative. The
distribution can depend on the true input and the entire traversal.
It is the same distribution even if Q is chosen after seeing it.

This gives a sufficient condition for saving a logarithmic factor
over [FLOOD](FLOOD.md) at constant t. I don't know whether the
condition holds for general matroids.

## What the decoder has to distinguish

Use the [public traversal](LOAD_REPLAY.md#the-public-traversal),
with the different record population below. At a nonleaf node v of
size m put L = ceil(log₂ m). Use a strict cheap-first order and the
actual local optimum G. In its fundamental graph direct edges from
winners to outsiders. Insert outsiders in increasing order, closing
and removing a component as soon as its size exceeds L³. The final
outsider in each closed block is its trigger. Give the remaining
terminal components a common last date. Every crossing points
forward. See [the closing construction](SEAL.md).

Give the decoder G, the ordered trigger IDs and their anchor
positions, and each closed block's size and winner count. Also
give each closed block a colour. Greedily colour subsets of the
node ground so distinct sets at symmetric difference at most L
have different colours. A set has at most ∑_{i=1}^L binom(m,i)
such neighbours. Thus O(L²) bits per block suffice. Including the
header, this costs O(m/L) bits per node since there are at most
m/L³ triggers. Along a path the values of L at least halve until
the cutoff, so by increasing the fixed cutoff the total fits in n
bits. All colour tables are public.

Decode one closed block B at a time, removing all earlier blocks.
Enumerate sets C of the stated size, winner count and colour that
contain the trigger and are predecessor-closed in the remaining
graph. One may further require extendibility to a closing plan with
this header and decoded prefix under some order consistent at node
entry giving G. Use a fixed rule throughout. B always qualifies.
After the last trigger the remaining components are determined.

For each alternative e = (v,B,C), C ≠ B, put

    a_e = 1_C − 1_B,      d_e = |B △ C| > L.

The decoder will minimise the sum of scores over the candidate
sets. It needs no order among elements of a block.

## The least variation and its dual

A score history s assigns a real number to every live label x at
every nonleaf node v. Inherit values along the **public** recursion,
starting at zero above the root. Charge no cost for disappearing.

    Var(s) = ∑_{v,x} |s(v,x) − s(parent(v),x)|.
    V = min Var(s) subject to a_e · s(v) ≥ d_e for every e.

Twice the block ordinal works since each newly added label is later
than every omitted one and the counts agree. Use zero for V if
there are no alternatives. The dual maximises ∑ μ_e d_e with μ ≥ 0
and, for each v,x,

    |∑_{u at or below v carrying x} ∑_{e at u} μ_e a_e(x)| ≤ 1.

Indeed write each score as a sum of increments, splitting each
increment into positive and negative parts. Its column contains
exactly the indicated suffix on x's path, with the corresponding
sign. The primal is feasible and bounded below, so finite LP duality
gives equality and rational optimisers.

For V positive take π_e = μ_e d_e / V at a dual optimum. For **any**
test scores z, expanding in increments gives

    |E_π[a_e · z(v) / d_e]| ≤ Var(z)/V.                      (1)

The absolute value is outside the expectation. We need a separate
argument to prevent cancellation.

## Test by optimising inside the true blocks

Fix any strict order Q extending the final transcript. At v let H_v
be its optimum on the public minor. Let J_v be the union of its
optima on the projections to the **hidden** blocks at G, including
terminal components. Project to D by contracting G outside D and
restricting to D. Keep the triggers in these problems.

Use z(v) = −1_{J_v}. Then

    a_e · z(v) = |J_v ∩ B| − |J_v ∩ C|
               = |G ∩ C| − |J_v ∩ C| = slack(Q,C) ≥ 0.

The middle equality uses the two winner counts. For every remaining
block D, C ∩ D is predecessor-closed inside D. Its winners span it
in the projection because each outsider's fundamental circuit there
uses only its neighbours in D. Its rank is therefore |G ∩ C ∩ D|.
Independence bounds the number selected by J_v in this intersection.
Sum over D. Equivalently, in any exchange matching from G to J_v
within blocks, no edge enters C and the slack counts edges leaving C.

Let F be total public cover size plus skipped public triggers, R
the number of true forecast rows left unresolved, and T the geometric
exceptions plus public skips, as in [degree replay](LOAD_REPLAY.md).
The three true rows per label are determined by the hidden blocks
and anchors alone. Count unresolved comparisons after the probes
at their node. The hidden crossing cover gives F ≤ R+T, and the
usual anchor estimate gives E T ≤ n/2²⁰ with a large fixed cutoff.

On public splits the [improving cut bound](../exchanges/IMPROVING_CUTS.md)
and one possible miss per skipped trigger give Var(1_H) ≤ n+2F.
On the hidden splits every Q-improving crossing must meet an
unresolved or exceptional endpoint. Applying the same bound before
any trigger deletion gives ∑_v |H_v △ J_v| ≤ 2(R+T). Each changed
bit affects at most two increments because child grounds are disjoint.
Consequently

    Var(z) ≤ n + 2F + 4(R+T) ≤ n + 6(R+T).                  (2)

Equations (1) and (2) hold simultaneously for every Q. In particular
any mixture of completions also satisfies this bound.

## Paying for a score history without knowing the future

Keep integer approximations to 4s, initially zero. Retain the old
integer while its error is at most two. Otherwise round to nearest.
The score gap after rounding is at least 4d_e − 2d_e, so the decoder
recovers every block by induction. Total absolute integer change
is at most 8V. To see this, charge twice the absolute residual as
potential. With targets p,q and old and new integers u,v,

    |v−u| + 2|v−q| ≤ 2|u−p| + 2|q−p|.

For a change the left side is at most |u−q| + 3/2 and |u−q| > 2.
Otherwise use the triangle inequality. Sum down each label path.

Run the [weighted row search](../prices/SHARED_PRICES.md#2-a-single-population-of-records)
with p = 2^(−c), b = 2²⁰ t c and b+c probes per row. Give each
record a uniform root mask, independent flips at rate p on descent,
and the headers above. Code each integer increment by two nonnegative
counts for its positive and negative parts, each with mass (1−p)p^j
for count j. Cap counts at 64n³, sending unused mass to blanks.
Indeed the ordinal solution has variation at most 2n per coordinate
over at most n² coordinates by strict size decrease. Enumerate all
messages before the probes at each node. Invalid records give blanks.
Future information is used only to identify a successful record in
hindsight. All records share the same public recursion.

There are at most 4Hn nonleaf visits counting labels, each with at
most three default charges of −log₂(1−p) ≤ 2p and three row growth
charges of log₂(1+p) ≤ 2p. Root and headers cost at most 2n.
The true mask changes at most 2F times. Each unresolved true row
multiplies the witness mass by at least 2^b. Comparing to total mass
gives, with room to spare,

    bR ≤ 64n + 2cF + 8cV,
    b(R+T) ≤ 128n + 16cV + 2bT.

If F > n/128 and T ≤ n/1024 these imply V > 256tn and
64t(n+6(R+T)) < V. This proves the claimed obstruction by (1)–(2).
The exceptional event bound follows by Markov's inequality.

In particular, suppose on every traversal with small T one can
mix consistent orders so that **each** alternative has expected
slack at least d_e/(64t). Averaging in either order contradicts the
obstruction on failure. Expected misses are then at most
n/128 + n/1024 < n/96. If this holds throughout the required minors,
[fresh prediction repair](../repair/PREDICT.md) gives exact expected
O(t n H c) comparisons with the original H as ceiling. The test
concerns the traversal of this predictor. It supplies no RAM bound.

## Verification

[CutReplay.lean](../../LinearMatroid/CutReplay.lean) checks the
single-path suffix inequality, local rounding potential, summed
margin and scaled failure arithmetic. LP duality, the matroid
argument, coding and the algorithmic consequence are written proofs.

[Counting changes of direction](TURN_REPLAY.md) uses the same variation estimate to recover order implications from aggregate basis counts.
